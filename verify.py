#!/usr/bin/env python3
"""Finite checks for the two-block table proof. Only the standard library is used.

No MSO translation, parity complementation or cost-automata decision engine is
implemented. Lemma numbers refer to the accompanying paper.
"""
from functools import lru_cache
from itertools import combinations, product


def require(test, context):
    if not test:
        raise AssertionError(context)


def subsets(items, size=None):
    items = tuple(items)
    for n in range(1 + (len(items) if size is None else min(len(items), size))):
        yield from combinations(items, n)


def lt(x, y):
    return x != y and y.startswith(x)


def meet(x, y):
    for i, (u, v) in enumerate(zip(x, y)):
        if u != v:
            return x[:i]
    return x if len(x) <= len(y) else y


# 1. Exact small-budget comparisons of regularly presented infinite objects.
# A forest is a sorted tuple of nodes (colour, first-move name or 0, forest).
# A return move only needs distinct fresh nodes. The order of their coordinates
# can be recovered in any isomorphic copy. A first tuple uses distinct names.
def no_nodes(b):
    return (frozenset([()]),) + (frozenset(),) * b


@lru_cache(maxsize=20000)
def combine(label, root_name, left, right):
    b = len(left) - 1
    result = [set() for _ in range(b + 1)]
    for i, a in enumerate(left):
        for j, d in enumerate(right[:b + 1 - i]):
            k = i + j
            for u, v in product(a, d):
                below = tuple(sorted(u + v))
                if root_name:
                    result[k].add(((label, root_name, below),))
                else:
                    result[k].add(below)
                    if k < b:
                        result[k + 1].add(((label, 0, below),))
    return tuple(map(frozenset, result))


def partitions(names):
    for root in (0,) + names:
        rest = tuple(n for n in names if n != root)
        for left in subsets(rest):
            yield root, left, tuple(n for n in rest if n not in left)


def records(graph, b):
    """Return all exact tables of extension diagrams, by node and name set.

    The unmarked table grows by finite depth and stabilizes because each
    tuple has finite depth. With names, take a least fixed point of SETS of
    tables, with exact unmarked tails. Iteration bounds the depth of names
    only. Every produced table has a real placement, and all placements
    occur after finitely many iterations.
    """
    empty = no_nodes(b)
    unmarked = {v: empty for v in graph}
    while True:
        nxt = {v: combine(c, 0, unmarked.get(l, empty), unmarked.get(r, empty))
               for v, (c, l, r) in graph.items()}
        if nxt == unmarked:
            break
        unmarked = nxt

    by = {(v, ()): {unmarked[v]} for v in graph}
    by[None, ()] = {empty}
    for names in subsets(range(1, b + 1)):
        if not names:
            continue
        by[None, names] = set()
        for v in graph:
            by[v, names] = set()
        # Dependencies with the same name set arise only down one child.
        changes = True
        while changes:
            changes = False
            for v, (colour, l, r) in graph.items():
                out = by[v, names]
                old = len(out)
                for top, first, second in partitions(names):
                    for u, w in product(by[l, first], by[r, second]):
                        out.add(combine(colour, top, u, w))
                changes |= len(out) > old
    return {v: tuple(frozenset(by[v, tuple(range(1, k + 1))])
                     for k in range(b + 1)) for v in graph}


def leq(left, right):
    """Lemma 1. For each first placement find one smaller return table."""
    for sources, targets in zip(left, right):
        groups = {}
        for table in targets:
            groups.setdefault(table[0], []).append(table)
        for s in sources:
            if not any(all(y <= x for x, y in zip(s, t))
                       for t in groups.get(s[0], ())):
                return False
    return True


def diagrams(t, names, extra):
    selected = set(names) | set(extra)
    children = {v: [] for v in selected}
    tops = []
    for v in sorted(selected):
        parent = next((v[:i] for i in range(len(v) - 1, -1, -1)
                       if v[:i] in selected), None)
        if parent is None:
            tops.append(v)
        else:
            children[parent].append(v)

    def build(v):
        return t[v], names.get(v, 0), tuple(sorted(map(build, children[v])))
    return tuple(sorted(map(build, tops)))


def brute_records(t, b):
    from itertools import permutations
    answer = []
    for k in range(b + 1):
        r = set()
        for xs in permutations(t, k):
            names = {x: i + 1 for i, x in enumerate(xs)}
            r.add(tuple(frozenset(diagrams(t, names, ys)
                                  for ys in combinations(set(t) - set(xs), j))
                        for j in range(b + 1)))
        answer.append(frozenset(r))
    return tuple(answer)


def finite_graph(t):
    return {v: (c, v+'0' if v+'0' in t else None,
                   v+'1' if v+'1' in t else None) for v, c in t.items()}


def regular_checks():
    # Z is the all-zero cone. L0,L1 alternate from 0 and 1.
    # H(j,d) has a zero cone at 0^d. T(d) has only one red at 0^d.
    # C(d) is the zero context with hole at 0^d and local path bit (A).
    graph = {'z': ('a', 'z', 'z'), 'L0': ('a', 'L1', 'L1'),
             'L1': ('b', 'L0', 'L0'), 'C0': ('#', None, None),
             'T0': ('b', 'z', 'z')}
    for d in range(1, 13):
        graph['T'+str(d)] = ('a', 'T'+str(d-1), 'z')
        graph['C'+str(d)] = ('A', 'C'+str(d-1), 'z')
        for j in (0, 1):
            child = (1-j, d-1) if d > 1 else 'z'
            graph[j, d] = ('ab'[j], child, 'L'+str(1-j))
    for b in (1, 2):
        rec = records(graph, b)
        d = b.bit_length()
        for j in (0, 1):
            low, high = rec['L'+str(j)], rec[j, d]
            require(leq(low, high) and not leq(high, low),
                    ('strict comparison', j, b))
        # P = high0 or low1, N = low0 or high1, on these four examples.
        pos = [rec[0, d], rec['L1']]
        neg = [rec['L0'], rec[1, d]]
        require(all(not (leq(x, y) and leq(y, x)) for x, y in product(pos, neg)),
                ('no shared vector', b))
        for prefix in ('T', 'C'):
            a, z = rec[prefix+'11'], rec[prefix+'12']
            require(leq(a, z) and leq(z, a), ('deep agreement', prefix, b))
            require(not leq(rec[prefix+'0'], rec[prefix+'1']),
                    ('visible shallow difference', prefix, b))
        print('Exact regular unfoldings at b=%d: %d first-move tables' %
              (b, sum(len(s) for v in rec.values() for s in v)))
    combine.cache_clear()


def minimum_cover(positive, negatives):
    """Synthesize disjoint groups of vectors, or return None on failure."""
    for indices in subsets(range(len(negatives))):
        if any(all(v in negatives[i] for i in indices) for v in positive):
            continue
        groups = {}
        for v in positive:
            i = next(i for i in indices if v not in negatives[i])
            groups.setdefault(i, set()).add(v)
        return groups
    return None


def check_cover(positive, negatives, expected):
    result = minimum_cover(positive, negatives)
    case = (positive, negatives, expected, result)
    if expected is None:
        require(result is None, ('false cover', case))
        return
    require(result is not None and len(result) == expected, ('minimum size', case))
    seen = set()
    for i, part in result.items():
        require(part and part.isdisjoint(negatives[i]), ('missed index', case))
        require(part.isdisjoint(seen), ('overlapping pieces', case))
        seen.update(part)
    require(seen == positive, ('positive vectors', case))


def check_covering():
    # Independent baseline. Enumerate every legal nonempty union of cells
    # and then families of these unions. Overlap is allowed in the baseline.
    universe = frozenset(range(3))
    cells = tuple(frozenset(s) for s in subsets(universe))
    yes = no = 0
    for ell in range(5):
        for negatives in product(cells, repeat=ell):
            legal = [part for part in cells if part and
                     any(part.isdisjoint(neg) for neg in negatives)]
            opt = {}
            for family in subsets(legal):
                covered = frozenset().union(*family)
                opt.setdefault(covered, len(family))
            for pos in cells:
                best = min((size for union, size in opt.items() if pos <= union),
                           default=None)
                check_cover(pos, negatives, best)
                yes += best is not None
                no += best is None
    require(yes + no == 37448, 'coverage of the vector enumeration')
    print('Minimum covers on three vectors, 0 to 4 negatives: '
          '%d coverable, %d noncoverable' % (yes, no))

    # Infinite single-red trees in the introduction. The graph keeps
    # directions, while mutual leq identifies the unordered budget classes.
    graph = {'z': ('a', 'z', 'z'), '': ('b', 'z', 'z')}
    for d in (1, 2):
        for digits in product('01', repeat=d):
            w = ''.join(digits)
            graph[w] = (('a', w[1:], 'z') if w[0] == '0'
                        else ('a', 'z', w[1:]))
    addresses = ('0', '1', '00', '01', '10', '11')
    shallow = records(graph, 1)
    require(all(leq(shallow[u], shallow[v]) for u, v in product(addresses, repeat=2)),
            'one shared budget-one class')
    rec = records(graph, 2)
    vectors = {}
    for w in addresses:
        vectors[w] = frozenset(u for u in addresses
                               if leq(rec[w], rec[u]) and leq(rec[u], rec[w]))
        require(vectors[w] == {u for u in addresses if len(w) == len(u)},
                ('depth classes', w))
    positive = {vectors['0'], vectors['00']}
    for first, answer in [('1', 2), ('01', None)]:
        negatives = ({vectors[first]}, {vectors['11']})
        for neg in negatives:
            check_cover(positive, (neg,), None)
        check_cover(positive, negatives, answer)
    # Three negatives with every index essential, and one shared class
    # in three disjoint singleton negatives.
    check_cover({0, 1, 2}, ({1, 2}, {0, 2}, {0, 1}), 3)
    check_cover(positive, tuple({vectors[w]} for w in ('01', '10', '11')), None)
    print('Red addresses: one class at b=1. At b=2 identical pairwise answers, '
          'minimum two versus no cover')
    combine.cache_clear()


def check_cycles():
    # The change time of a coordinate is 0 for always true, m for never true.
    tested = 0
    for width in range(4):
        for ell in range(5):
            m = ell * (width + 1) + 1
            for times in product(range(m + 1), repeat=width):
                path = [tuple(t <= i for t in times) for i in range(m)]
                require(any(path[i] == path[i+ell] for i in range(m-ell)),
                        ('no constant cycle', ell, width, times))
                tested += 1
            # The shorter abstract chain can consist of width+1 plateaux
            # of length ell, none containing a full cycle.
            shorter = [(1 << j) - 1 for j in range(width+1) for _ in range(ell)]
            require(len(shorter) == m-1 and
                    all(shorter[i] != shorter[i+ell] for i in range(m-1-ell)),
                    ('shorter chain', ell, width))
    print('Constant cycles: %d monotone paths on 1 to 5 sides' % tested)


# 2. Finite models of the order operations. Leaves other than # stand for
# truncations. These checks concern induced orders, not acceptance of leaves.
def full_shapes(forks):
    if not forks:
        yield ('',)
        return
    for n in range(forks):
        for a, b in product(full_shapes(n), full_shapes(forks-n-1)):
            yield ('',) + tuple('0'+x for x in a) + tuple('1'+x for x in b)


def colour(t, hole):
    return {x: '#' if x == hole else
            (c.upper() if hole is not None and lt(x, hole) else c.lower())
            for x, c in t.items()}


def small_models():
    for n in range(4):
        for shape in full_shapes(n):
            holes = [None] + [x for x in shape if x+'0' not in shape]
            assignments = (product('ab', repeat=len(shape)) if n < 3
                           else ['a'*len(shape), 'abababa'])
            for cs in assignments:
                for h in holes:
                    yield colour(dict(zip(shape, cs)), h)


def cut(t, marks):
    old = set(marks) | {''} | {x for x in t if t[x] == '#'}
    s = old | {meet(x, y) for x, y in combinations(old, 2)}
    require(len(s) <= 2*len(old)-1 and
            all(meet(x, y) in s for x, y in combinations(s, 2)),
            'meet closure')
    ports = {}
    parts = set(s)
    for x in s:
        for digit in '01':
            y = x + digit
            if y not in t:
                continue
            v = min((a for a in s if a.startswith(y)), key=len, default=None)
            local = {a[len(y):]: c for a, c in t.items()
                     if a.startswith(y) and (v is None or not lt(v, a))}
            hole = v[len(y):] if v is not None else None
            ports[y] = v, colour(local, hole)
            for u in local:
                if u == hole:
                    continue
                require(y+u not in parts, 'overlap')
                parts.add(y+u)
    require(parts == set(t), 'partition')
    return s, ports


def reassemble(t, s, ports, compress):
    # Swap the two ports at alternate skeleton depths. If compress is set,
    # replace all context gaps by #. Also record the actual return injection.
    out, back = {}, {}

    def build(x, z):
        out[z], back[z] = t[x], x
        for old, new in zip('01', '10' if len(x) % 2 == 0 else '01'):
            y = x+old
            if y not in ports:
                continue
            v, gap = ports[y]
            if compress and v is not None:
                gap = {'': '#'}
            for u, c in gap.items():
                w = z+new+u
                if c == '#':
                    build(v, w)
                else:
                    out[w], back[w] = c, y+u
    build('', '')
    h = next((x for x in out if out[x] == '#'), None)
    newtree = colour(out, h)
    require(set(back.values()) >= s and len(set(back.values())) == len(back),
            'skeleton vertices or injection')
    if not compress:
        require(len(back) == len(t), 'isomorphism')
    for x in newtree:
        require(newtree[x] == t[back[x]], 'reconstructed flag or colour')
        for y in newtree:
            require(lt(x, y) == lt(back[x], back[y]), 'order or reflection')


def check_cuts():
    models = cuts = 0
    seen = set()
    for t in small_models():
        key = tuple(sorted(t.items()))
        if key in seen:
            continue
        seen.add(key)
        models += 1
        require(brute_records(t, 2) == records(finite_graph(t), 2)[''],
                ('direct extension tables', key))
        for marks in subsets(t, 2):
            s, ports = cut(t, marks)
            reassemble(t, s, ports, False)
            reassemble(t, s, ports, True)
            cuts += 1
    print('Direct tuple checks: %d models, %d cuts with two reconstructions each'
          % (models, cuts))
    combine.cache_clear()


def check_maximality():
    # Independent coordinates of a joint placement. Test all possible families
    # of actual truth sets, including ones whose projections omit nonmaxima.
    universe = range(8)
    def below(a, b):
        return (a & b) == a
    groups = {}
    for family in subsets(universe):
        feasible = tuple(x for x in universe if any(below(x, y) for y in family))
        groups.setdefault(feasible, []).append(family)
    tested = strict = 0
    for feasible, families in groups.items():
        maxima = {x for x in feasible if
                  all(x == y or not below(x, y) for y in feasible)}
        # All sides at once, even if a nonmaximal placement must move.
        common = set(universe).intersection(*families)
        require(maxima <= common, ('simultaneous maxima', feasible))
        for a, b in product(families, repeat=2):
            for start in a:
                choices = {x for x in maxima if below(start, x)}
                require(choices and choices <= set(a) & set(b), 'maximal projection')
                strict += start not in b
                tested += 1
    require(strict > 0, 'missing strict case')
    print('Simultaneous projection: %d placements, %d requiring a move'
          % (tested, strict))


# 3. Least sets of small forests in a finite grammar versus the displays.
# Entries are (colour, child_1, child_2, ...), arity zero through two.
def attach(a, children, b):
    empty = no_nodes(b)
    return combine(a, 0, *(tuple(children) + (empty,) * (2-len(children))))


def forest_union(items, b):
    combined = [set() for _ in range(b+1)]
    for table in items:
        for i, fs in enumerate(table):
            combined[i].update(fs)
    return tuple(map(frozenset, combined))


def grammar_closure(grammar, b):
    # No forest at all initially, even of length zero. A nonterminal has
    # to become productive before it can contribute the empty selection.
    state = {q: (frozenset(),) * (b+1) for q in grammar}
    while True:
        new = {}
        for q, rules in grammar.items():
            new[q] = forest_union(
                (attach(a, [state[r] for r in children], b)
                 for a, *children in rules), b)
        if new == state:
            return new
        state = new


def collapse(grammar):
    reach = {q: {q} | {s for rule in rules for s in rule[1:]}
             for q, rules in grammar.items()}
    for v in grammar:
        for q in grammar:
            if v in reach[q]:
                reach[q].update(reach[v])
    component = {q: min(v for v in reach[q] if q in reach[v]) for q in grammar}
    result = {}
    for q, rules in grammar.items():
        dst = result.setdefault(component[q], set())
        for a, *children in rules:
            dst.add((a,) + tuple(component[r] for r in children))
    return component, {q: tuple(sorted(rs)) for q, rs in result.items()}


def sample_profiles(grammar, b, extra):
    """Compute exact small forests in long, finite samples, without expanding
    identical copies of a continuation. Also track the full unfolded sizes."""
    @lru_cache(None)
    def kinds(q):
        decorated = []
        for a, *children in grammar[q]:
            options = [(None,) if r == q else kinds(r) for r in children]
            for choice in product(*options):
                decorated.append((a,) + choice)
        exits = [d for d in decorated if None not in d]
        loops = [d for d in decorated if None in d]
        forks = [d for d in loops if d.count(None) == 2]
        require(exits, ('unproductive component', q))

        def fill(d, tail=None):
            children = [tail if item is None else item for item in d[1:]]
            return (1 + sum(x[0] for x in children),
                    attach(d[0], [x[1] for x in children], b))

        if not loops:
            return tuple(fill(d) for d in exits)
        if not forks:
            out = []
            for exit_rule in exits:
                t = fill(exit_rule)
                for _ in range(b + extra):
                    for d in reversed(loops):
                        t = fill(d, t)
                out.append(t)
            return tuple(out)
        t = fill(exits[0])
        for _ in range(b + extra):
            # Binary arrangement of the decorated rules. A branch that
            # reaches an embedded exit has no continuation in this component.
            level = [fill(d, t) for d in decorated]
            while len(level) > 1:
                x, y = level.pop(), level.pop()
                level.append(fill((forks[0][0], x, y)))
            t = level[0]
        return (t,)
    return {q: kinds(q) for q in grammar}


def check_displays():
    grammar = {
        'd': [('a',), ('b',)],
        'w': [('a', 'x', 'd'), ('b',)],
        'x': [('b', 'w'), ('a', 'd'), ('a',)],
        'r': [('a', 's', 's'), ('b', 'w'), ('a', 'd', 's')],
        's': [('b', 'r'), ('a',), ('b', 'd')],
        't': [('a', 'r', 'w'), ('b', 'x', 'd')],
    }
    comp, merged = collapse(grammar)
    require(len(merged) == 4, 'component structure')
    total = largest = terms_checked = 0
    for b in range(1, 5):
        original, combined = (grammar_closure(g, b) for g in (grammar, merged))
        for q in grammar:
            require(original[q] == combined[comp[q]], ('collapsed grammar', b, q))
        samples = [sample_profiles(merged, b, i) for i in (1, 2)]
        for q, required in combined.items():
            for family in samples:
                for size, table in family[q]:
                    largest = max(largest, size)
                    require(all(s <= r for s, r in zip(table, required)),
                            ('extraneous pattern', q, b))
            total += sum(map(len, required))
        exact = small_terms(merged, b)
        for q, terms in exact.items():
            for term in terms:
                terms_checked += 1
                n, pattern = as_pattern(term)
                require(any((pattern,) in u[1][n] and (pattern,) in v[1][n]
                            for u, v in zip(samples[0][q], samples[1][q])),
                        ('missing common kind', q, term))
    combine.cache_clear()
    print('Grammar closure: %d forest entries, %d terms, largest sample %d nodes'
          % (total, terms_checked, largest))


def small_terms(grammar, b):
    terms = {q: [set() for _ in range(b + 1)] for q in grammar}
    for size in range(1, b + 1):
        for q, rules in grammar.items():
            for a, *children in rules:
                for lengths in product(range(1, size), repeat=len(children)):
                    if sum(lengths) != size - 1:
                        continue
                    options = [terms[r][j] for r, j in zip(children, lengths)]
                    for choice in product(*options):
                        terms[q][size].add((a,) + choice)
    return {q: set().union(*sizes) for q, sizes in terms.items()}


def as_pattern(t):
    kids = [as_pattern(u) for u in t[1:]]
    return (1 + sum(n for n, _ in kids),
            (t[0], 0, tuple(sorted(shape for _, shape in kids))))


def check_one_bound():
    # A genuine D_F on {a,b}. Forbid a b strictly above another b.
    def rules(letter, state):
        return [(letter,) + (state,) * n for n in (0, 1, 2)]
    grammar = {'d': rules('a', 'd'), 'q': rules('a', 'q') + rules('b', 'd')}
    all_trees = {'q': rules('a', 'q') + rules('b', 'q')}

    def forbidden(t, seen=False):
        if seen and t[0] == 'b':
            return True
        return any(forbidden(s, seen or t[0] == 'b') for s in t[1:])

    b = 5
    allowed = small_terms(grammar, b)['q']
    candidates = small_terms(all_trees, b)['q']
    require(allowed == {t for t in candidates if not forbidden(t)}, 'bound grammar')
    closure = grammar_closure(grammar, b)['q']
    samples = [sample_profiles(grammar, b, i)['q'][0][1] for i in (1, 2)]
    for t in candidates:
        n, pat = as_pattern(t)
        for table in [closure] + samples:
            require(((pat,) in table[n]) == (t in allowed), ('exact bound', t))
    print('One forbidden pattern: %d allowed out of %d binary terms'
          % (len(allowed), len(candidates)))
    combine.cache_clear()


def check_parity_bounds():
    """Compare the forbidden lists with the actual tree and context profiles."""
    b = 4
    letters = 'abAB#'  # capitals mark the path to a hole
    universe = small_terms({'q': [(c,) + ('q',)*n
                                   for c in letters for n in range(3)]}, b)['q']

    def permitted(term):
        # Inspect labelled addresses, independently of the profile iteration.
        labels = {}

        def visit(t, x):
            labels[x] = t[0]
            for i, child in enumerate(t[1:]):
                visit(child, x+str(i))
        visit(term, '')
        colours = list(labels.values())
        path = [x for x in labels if labels[x] in 'A#']
        tree = set(colours) <= set('ab') and colours.count('b') <= 1
        context = (set(colours) <= set('aA#') and colours.count('#') <= 1
                   and all(lt(x, y) or lt(y, x) for x, y in combinations(path, 2))
                   and all(labels[x] == 'A' for y in path for x in labels if lt(x, y))
                   and not any(labels[x] == '#' and lt(x, y)
                               for x, y in product(labels, repeat=2)))
        return tree, context

    # Small forbidden patterns include nonadjacent pairs and triples whose
    # branching vertex need not be an ambient meet.
    forbidden = (set(), set())
    for t in universe:
        size, pat = as_pattern(t)
        if size <= 3:
            for i, ok in enumerate(permitted(t)):
                if not ok:
                    forbidden[i].add((pat,))

    def induced(t):
        return attach(t[0], [induced(child) for child in t[1:]], 3)

    # The unmarked fixed point for the all-zero tree, then the least
    # family of diagrams over every possible depth of a red point or hole.
    zero = no_nodes(b)
    while True:
        nxt = attach('a', [zero, zero], b)
        if zero == nxt:
            break
        zero = nxt

    def all_depths(end, spine):
        profile = end
        while True:
            nxt = forest_union([end, attach(spine, [profile, zero], b)], b)
            if nxt == profile:
                return profile
            profile = nxt

    profiles = (all_depths(attach('b', [zero, zero], b), 'a'),
                all_depths(attach('#', [], b), 'A'))
    for t in universe:
        size, pat = as_pattern(t)
        small = set().union(*induced(t))
        for i, expected in enumerate(permitted(t)):
            require(expected == forbidden[i].isdisjoint(small)
                    and expected == ((pat,) in profiles[i][size]),
                    ('parity bound', t, i))
    print('Parity bounds: %d ordered terms checked for both sorts' % len(universe))
    combine.cache_clear()


# 4. The 27 rows in the depth-parity example. Use 0 and 1 for E and O,
# 2 for Z. Check the main-path state assignments for all projected marks.
def check_parity_example():
    bits = (0, 1)
    zero = 2
    identities = {(a, a, b, b) for a, b in product(range(3), repeat=2)}
    long_rows = set(product(bits, repeat=4))
    require(2 + len(identities) + len(long_rows) == 27, 'row count')
    require((zero,)*4 in identities, 'all-zero side contexts')
    # The row on whole red trees ends at a red node with state E, giving
    # the same path calculation as that particular context requirement.
    top = (0, 0, 1, 0)
    join_cases = cuts = tight_cuts = 0
    join_inputs = set()
    for k in range(1, 6):
        z = no_nodes(k)
        while True:
            step = combine('a', 0, z, z)
            if step == z:
                break
            z = step
        ctx = combine('#', 0, no_nodes(k), no_nodes(k))
        for _ in range(k):
            longer = combine('A', 0, ctx, z)
            require(all(s <= t for s, t in zip(ctx, longer)), 'zero context growth')
            ctx = longer
        require(ctx == combine('A', 0, ctx, z), ('context plateau', k))
        if k > 3:
            continue
        # The manuscript's sharp counting threshold and its predecessor.
        threshold = k*(k+1) + 1
        boundary = tuple(range(0, threshold, k))
        require(len(boundary) == k+2 and boundary[-1] == threshold-1 and
                max(j-i-1 for i, j in zip(boundary, boundary[1:])) == k-1,
                ('sharp predecessor', k))
        for m in (threshold, threshold+1):
            for internal in subsets(range(1, m), k):
                levels = (0,) + internal + (m,)
                require(max(j-i-1 for i, j in zip(levels, levels[1:])) >= k,
                        ('tight threshold', k, m, internal))
                tight_cuts += 1
        # Retain the original, larger test lengths for the state joins.
        for parity in bits:
            bound = (2*k+5)*(k+1)
            length = bound + (parity - bound) % 2
            # Project each side mark to its point of attachment on the path.
            # Closing under meets with the terminal adds no other path levels.
            shapes = set()
            for internal in subsets(range(1, length), k):
                levels = (0,) + internal + (length,)
                gaps = [j-i-1 for i, j in zip(levels, levels[1:])]
                big = max(gaps)
                require(big >= k, 'no long gap')
                shapes.add((len(gaps), gaps.index(big)))
                cuts += 1
            for row in list(long_rows) + [top]:
                for start in bits:
                    if row[2*start] ^ row[2*start+1] != parity:
                        continue
                    for n, at in shapes:
                        path_states = []
                        for a, b in (row[:2], row[2:]):
                            states = [a ^ (j % 2) if j <= at else b ^ ((n-j) % 2)
                                      for j in range(n+1)]
                            require((states[0], states[-1]) == (a, b), 'endpoint')
                            path_states.append(states)
                        for j in range(n):
                            requirements = tuple(v for st in path_states
                                                 for v in (st[j] ^ 1, st[j+1]))
                            menu = long_rows if j == at else identities
                            require(requirements in menu, 'port transition')
                        join_inputs.add((k, parity, row, start, n, at))
                        join_cases += 1
    require((join_cases, len(join_inputs)) == (646, 608), 'join accounting')
    print('Parity example: %d projected cuts, %d join executions, '
          '%d distinct (k, parity, row, start, n, at) inputs'
          % (cuts, join_cases, len(join_inputs)))
    print('Tight path lengths: %d projected cuts plus three boundary examples'
          % tight_cuts)
    combine.cache_clear()


def main():
    regular_checks()
    check_covering()
    check_cycles()
    check_cuts()
    check_maximality()
    check_displays()
    check_one_bound()
    check_parity_bounds()
    check_parity_example()
    print('PASS: finite checks only. The unrestricted decision proof is analytic.')


if __name__ == '__main__':
    main()
