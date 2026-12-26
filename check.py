#!/usr/bin/env python3
"""Certificate replay. Standard Python 3.9+ and the bundled horizontal.txt."""
from collections import defaultdict
from itertools import product
from math import comb
from pathlib import Path
import sys

if not __debug__:
    sys.exit("Remove -O to enable assertions.")

# I0 and I1 feed the two middle copies. Inputs (gate, blocks back).
gates = {
    'clk': [('I0',0)], 'r': [('I1',0)], 'one': [],
    'u': [], 'nu': [('u',0)], 'first': [('one',1)],
    'init': [('first',0),('clk',0),('nu',0)],
    'nl': [('r',2)], 'nc': [('r',1)], 'nr': [('r',0)],
    'empty': [('r',1),('r',0)],
    'full': [('nl',0),('nc',0),('nr',0)],
    'step': [('empty',0),('full',0)],
    'neg': [('init',0),('step',0)],
    'O0': [], 'O1': [('neg',0)]
}

guard = {0, 1, 4, 5, 16, 17}
toy = dict(I0=62, I1=106, O0=784, O1=828, clk=109, r=112, one=123,
           u=130, nu=149, first=154, init=187, nl=188, nc=253, nr=267,
           empty=307, full=418, step=470, neg=556)


def inspect(w, a):
    """Check the underlying modular and left-edge conditions exhaustively."""
    live = guard | set(a.values())
    assert len(live) == len(guard) + len(a) and min(live) == 0 and max(live) < w
    pairs = defaultdict(set)
    for v, u in product(live, repeat=2):
        pairs[(v-u) % w].add((v,u))
    # Every unused residue can subtract to an earlier guard in its block.
    blanking = set(range(w)) - pairs.keys()
    assert all(r in live or any(r-b in blanking for b in guard) for r in range(w))
    vertical = w + a['I0'] - a['O0']
    assert 0 < vertical < w
    assert not pairs[(vertical+1) % w]  # also at equality
    assert pairs[vertical] == {(a['I0'],a['O0']), (a['I1'],a['O1'])}
    assert a['O1'] - a['I1'] == a['O0'] - a['I0']
    links = set()
    for dest, inputs in gates.items():
        for src, delay in inputs:
            assert pairs[(a[dest]-a[src]) % w] == {(a[dest],a[src])}
            d = delay*w + a[dest]-a[src]
            assert d > 0
            links.add(d)
    for src, dest in [('one','u'), ('first','step')]:
        assert pairs[(a[dest]-a[src]) % w] == {(a[dest],a[src])}
    return blanking | links, vertical


def standard_layout():
    # A greedy ruler, independent of the compact table.
    marks, distances = [0], set()
    for _ in range(len(gates)-1):
        n = marks[-1] + 1
        while any(n-i in distances for i in marks):
            n += 1
        distances.update(n-i for i in marks)
        marks.append(n)
    R = marks[-1]+1
    a = {}
    for j in range(2):
        a['I'+str(j)] = 40*(6*R+marks[j])
        a['O'+str(j)] = 40*(10*R+marks[j])
    for g, m in zip(list(gates)[:-2], marks[2:]):
        a[g] = 40*(8*R+m)
    return 960*R, a


def raw(horizontal, dx, size, height):
    """Direct game play using only the integer subtractions. P is one.

    Use bit sets to process all horizontal successors of each newly found
    losing position at once. The next undecided position must be losing.
    """
    all_cells = (1 << size)-1
    forbid = 1 + sum(1 << d for d in horizontal)
    p = 0
    for _ in range(height):
        remaining = all_cells & ~(p << dx)
        p = 0
        while remaining:
            point = remaining & -remaining
            p |= point
            remaining &= ~(forbid << (point.bit_length()-1))
        yield p


def reference(blocks, height, e):
    """Independent elementary cellular automaton, with explicit bit names."""
    old = [0]*blocks
    for t in range(height):
        new = []
        bitmap = 0
        for i in range(blocks):
            l,c,r = (int(i >= j and old[i-j]) for j in (3,2,1))
            f = (110 >> (4*l + 2*c + r)) & 1
            u = e is None or i < e
            clock = bool(i and t)
            init = not t and bool(i) and u
            value = int(init) if not t else f
            new.append(value)
            truth = dict(I0=not clock, I1=not r, clk=clock, r=r, one=True,
                         u=u, nu=not u, first=not i, init=init,
                         nl=not l, nc=not c, nr=not r,
                         empty=not(c or r), full=l and c and r,
                         step=f, neg=not value, O0=True, O1=value)
            assert truth.keys() == toy.keys()
            positions = guard | {toy[key] for key, bit in truth.items() if bit}
            bitmap |= sum(1 << r for r in positions) << (960*i)
        old = new
        yield bitmap


def square(moves, size):
    """Direct row-by-row normal play with the *actual* positive moves.

    No support assumption, grouping of positions or coordinate transform.
    Every move decreases y, so the whole row can be computed at once.
    """
    mask = (1 << size)-1
    rows = []
    for y in range(size):
        win = 0
        for xstep, ystep in moves:
            if ystep <= y:
                win |= rows[y-ystep] << xstep
        rows.append(mask & ~win)
    return rows


def check_square(moves, width, mirror):
    """Compare the expected diagonals with the directly evaluated square."""
    n = width*960
    board = square(moves, n)
    # A seed can move only to higher block indices. By time width all
    # data cells in this window are empty and the other gates have settled.
    expectation = list(reference(width, width+3, 2))
    assert expectation[-1] == expectation[-2]
    # Lines with y-x fixed. Use consecutive shifts to extract the P bits.
    for d in range(1-n, n):
        t = abs(d) if mirror else max(d,0)
        length = n-abs(d)
        cell = expectation[min(t, len(expectation)-1)] & ((1 << length)-1)
        x0, y0 = max(0,-d), max(0,d)
        for j in range(length):
            assert ((board[y0+j] >> (x0+j)) ^ (cell >> j)) & 1 == 0


def check_arithmetic():
    # Readout at all addresses. Increasing n by one sample must go one
    # tape tick farther, while keeping the same observed site.
    W = 960
    p, q = 2*W+1, 2*W
    for t, j, r in product([0, 1, 71, 10**25], range(5), range(W)):
        M = W*(2*t + 1 + j) + r
        x, y = p*M, q*(M+t) + W + r
        assert y-x == -W*j
        assert (x == y) == (j == 0)
        assert p*(M+2*W)-x == q*(M+2*W+t+1)+W+r-y == 2*W*p
        X, Y = x//p, y//q
        assert (Y-X, (X//W)-2*t-1, X%W) == (t,j,r)
        if j == 0:
            assert (X,Y) == (M,M+t) and x//q == Y

    # Evaluate a polynomial prefix by forward differences. Compare to
    # timing every round trip of a small marker counter independently.
    for d in range(1, 5):
        values = [d*(2*k+1)*k**d + 2*(k+1)+1 for k in range(1,d+4)]
        coeff = []
        while values:
            coeff.append(values[0])
            values = [b-a for a,b in zip(values,values[1:])]
        total = 2
        for k in range(1, 10):
            markers = [0]*d
            while True:
                carry = 1
                for j in range(d):
                    total += k+k+1
                    carry, markers[j] = divmod(markers[j]+carry, k)
                if carry:
                    break
            assert not any(markers)
            total += (k+1)*2 + 1
            assert total == 2 + sum(v*comb(k,j+1) for j,v in enumerate(coeff))
    print("Readout coordinates and clock prefixes matched.")


def main():
    check_arithmetic()
    w, a = standard_layout()
    inspect(w, a)
    print("General construction on example circuit: width", w)
    h, dx = inspect(960, toy)
    lengths = Path(__file__).with_name('horizontal.txt').read_text().split()
    assert sorted(h) == list(map(int, lengths))
    assert (len(h), dx) == (557, 238)
    assert (w, a['O0'] - a['I0']) == (241920,40320)
    print("Compact example:", len(h), "horizontal moves, one move", (dx,1))
    # Initially one occupied interval in coordinates i=1,...,e-1.
    n, rows = 48, 20
    for e in [None,2,5,11]:
        moves = h if e is None else h | {960*e + 7}
        data = list(raw(moves, dx, 960*n, rows))
        assert data == list(reference(n, rows, e))
        for j in [1,2]:
            probe = 960*j + 316
            assert probe not in moves
            witness = any(p & (p << probe) for p in data)
            changed = data != list(raw(moves | {probe}, dx, 960*n, rows))
            assert witness == changed == (j == 2)
    print(4*960*n*rows, "positions matched. All eight probe tests passed.")
    pos = [(d,d) for d in h | {2*960+7}] + [(dx,dx+1)]
    check_square(pos, 3, False)
    check_square(pos+[(dx+1,dx)], 3, True)
    print("Both strictly positive boards matched on all", (3*960)**2, "positions each.")


if __name__ == '__main__':
    main()
