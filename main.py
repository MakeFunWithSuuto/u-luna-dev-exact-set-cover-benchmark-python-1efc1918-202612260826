import gc
import os

gc.disable()

BIT = tuple(1 << i for i in range(65))
ID40 = tuple(range(40))


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def reduce_root(u: int, subs: list[int]) -> tuple[int, int, list[int]]:
    full = BIT[u] - 1
    bit_cnt = int.bit_count
    bit_len = int.bit_length
    b_tbl = BIT

    seen = set()
    act_subs = []
    once = 0
    twice = 0
    for s in subs:
        if s and s not in seen:
            if s == full:
                return 1, 0, []
            seen.add(s)
            act_subs.append(s)
            twice |= once & s
            once |= s
    if once != full:
        return -1, full, []

    rem = full
    forced = 0

    uniq_e = once & ~twice
    if uniq_e:
        for s in act_subs:
            if s & uniq_e and (s & rem):
                forced += 1
                rem &= ~s
                if not rem:
                    return forced, 0, []
        seen.clear()
        nxt = []
        for s in act_subs:
            m = s & rem
            if m and m not in seen:
                if m == rem:
                    return forced + 1, 0, []
                seen.add(m)
                nxt.append(m)
        act_subs = nxt

    m_cnt = len(act_subs)
    if m_cnt == 0:
        return (-1, rem, []) if rem else (forced, 0, [])

    act_subs.sort(key=bit_cnt)
    min_s = bit_cnt(act_subs[0])
    max_s = bit_cnt(act_subs[-1])
    if min_s == max_s and not forced:
        return 0, rem, act_subs

    avail = b_tbl[m_cnt] - 1
    elem_cov = [0] * u
    for j, s in enumerate(act_subs):
        bj = b_tbl[j]
        x = s
        while x:
            ei = bit_len(x) - 1
            elem_cov[ei] |= bj
            x ^= b_tbl[ei]

    while rem:
        changed = False

        # Forced units and uncovered dead-element check
        x = rem
        forced_mask = 0
        while x:
            ei = bit_len(x) - 1
            x ^= b_tbl[ei]
            ce = elem_cov[ei] & avail
            if not ce:
                return -1, rem, []
            if not (ce & (ce - 1)):
                forced_mask |= ce
        if forced_mask:
            while forced_mask:
                j = bit_len(forced_mask) - 1
                forced_mask ^= b_tbl[j]
                sj = act_subs[j] & rem
                if sj:
                    forced += 1
                    rem ^= sj
                    if not rem:
                        return forced, 0, []
                avail &= ~b_tbl[j]
            am = avail
            while am:
                j = bit_len(am) - 1
                bj = b_tbl[j]
                am ^= bj
                sj = act_subs[j] & rem
                act_subs[j] = sj
                if not sj:
                    avail ^= bj
                elif sj == rem:
                    return forced + 1, 0, []
            continue

        # Subset dominance via transpose intersection (only when subset sizes differ)
        lo_j = bit_len(avail & -avail) - 1
        hi_j = bit_len(avail) - 1
        if bit_cnt(act_subs[lo_j]) < bit_cnt(act_subs[hi_j]):
            am = avail
            while am:
                lsb = am & -am
                j = bit_len(lsb) - 1
                am ^= lsb
                sj = act_subs[j] & rem
                act_subs[j] = sj
                if not sj:
                    avail ^= lsb
                    changed = True
                    continue
                dom = avail ^ lsb
                x = sj
                while x and dom:
                    ei = bit_len(x) - 1
                    dom &= elem_cov[ei]
                    x ^= b_tbl[ei]
                if dom:
                    avail ^= lsb
                    changed = True
                    x = sj
                    while x:
                        ei = bit_len(x) - 1
                        elem_cov[ei] &= ~lsb
                        x ^= b_tbl[ei]
            if changed:
                continue

        # Element dominance on low-degree elements (fast & catches structural redundancies)
        x = rem
        while x:
            ei = bit_len(x) - 1
            be = b_tbl[ei]
            x ^= be
            if not (rem & be):
                continue
            ce = elem_cov[ei] & avail
            if not ce:
                return -1, rem, []
            if bit_cnt(ce) > 3:
                continue
            dom_e = rem ^ be
            t = ce
            while t and dom_e:
                j = bit_len(t) - 1
                dom_e &= act_subs[j]
                t ^= b_tbl[j]
            if dom_e:
                rem ^= dom_e
                x &= ~dom_e
                changed = True

        if not changed:
            break

    if not rem:
        return forced, 0, []

    res_subs = []
    am = avail
    while am:
        j = bit_len(am) - 1
        am ^= b_tbl[j]
        sj = act_subs[j] & rem
        if sj:
            res_subs.append(sj)
    return forced, rem, res_subs


def solve_component(comp_rem: int, comp_subs: list[int]) -> int:
    bit_cnt = int.bit_count
    bit_len = int.bit_length
    b_tbl = BIT

    k = bit_cnt(comp_rem)
    m = len(comp_subs)
    if k == 0:
        return 0
    all_k = b_tbl[k] - 1

    if comp_rem == all_k:
        raw_subs = comp_subs
        for s in raw_subs:
            if s == all_k:
                return 1
    else:
        elem_bits = []
        x = comp_rem
        while x:
            lsb = x & -x
            elem_bits.append(lsb)
            x ^= lsb
        pos_map = {eb: b_tbl[i] for i, eb in enumerate(elem_bits)}
        raw_subs = [0] * m
        for j, s in enumerate(comp_subs):
            ns = 0
            t = s
            while t:
                lsb = t & -t
                ns |= pos_map[lsb]
                t ^= lsb
            if ns == all_k:
                return 1
            raw_subs[j] = ns

    degs = [0] * k
    max_s_e = [1] * k
    co = [0] * k
    raw_sizes = [0] * m
    s_elems = [None] * m
    for j in range(m):
        s = raw_subs[j]
        sz = bit_cnt(s)
        raw_sizes[j] = sz
        el = []
        t = s
        while t:
            ei = bit_len(t) - 1
            el.append(ei)
            degs[ei] += 1
            co[ei] |= s
            if sz > max_s_e[ei]:
                max_s_e[ei] = sz
            t ^= b_tbl[ei]
        s_elems[j] = el

    sz_order = sorted(range(m), key=raw_sizes.__getitem__, reverse=True)
    max_sz = raw_sizes[sz_order[0]]
    min_sz = raw_sizes[sz_order[-1]]

    # Unweighted top-k lower bound
    acc = 0
    sum_lb = 0
    for j in sz_order:
        acc += raw_sizes[j]
        sum_lb += 1
        if acc >= k:
            break

    # Fast 1-pass greedy upper bound with early exit on subset size
    g = all_k
    ub = 0
    while g:
        best_s = 0
        best_g = 0
        for j in sz_order:
            if raw_sizes[j] <= best_g:
                break
            s = raw_subs[j]
            c = bit_cnt(s & g)
            if c > best_g:
                best_g = c
                best_s = s
        g &= ~best_s
        ub += 1

    if sum_lb >= ub:
        return ub

    # Root greedy packing lower bound
    ord_p = sorted(range(k), key=lambda e: bit_cnt(co[e]))
    pm0_raw = 0
    blk = 0
    pack_lb = 0
    for e in ord_p:
        be = b_tbl[e]
        if not (blk & be):
            pm0_raw |= be
            blk |= co[e]
            pack_lb += 1

    lb = pack_lb if pack_lb > sum_lb else sum_lb
    if lb >= ub:
        return ub

    # Fast 1-pass integer dual ascent when subset sizes differ
    iw = [1] * k
    use_w = False
    if max_sz > min_sz and k >= 8:
        e_subs: list[list[int]] = [[] for _ in range(k)]
        for j_s in range(m):
            for e_s in s_elems[j_s]:
                e_subs[e_s].append(j_s)
        d_cap = max_sz * 2
        iw_c = [2] * k
        w_cur = [sz * 2 for sz in raw_sizes]
        for e_s in sorted(range(k), key=lambda e: (max_s_e[e], degs[e])):
            sl = d_cap
            for j_s in e_subs[e_s]:
                d = d_cap - w_cur[j_s]
                if d < sl:
                    sl = d
                    if sl == 0:
                        break
            if sl > 0:
                iw_c[e_s] += sl
                for j_s in e_subs[e_s]:
                    w_cur[j_s] += sl
        if sum(iw_c) * max_sz > k * d_cap:
            g_val = iw_c[0]
            for v in iw_c[1:]:
                g_val = _gcd(g_val, v)
                if g_val == 1:
                    break
            if g_val > 1:
                iw_c = [v // g_val for v in iw_c]
            if any(v > 1 for v in iw_c):
                iw = iw_c
                use_w = True

    # Order elements so MSB (k-1) has smallest degree, largest dual weight, smallest neighborhood
    elem_order = sorted(range(k), key=lambda e: (-degs[e], iw[e], -bit_cnt(co[e])))
    inv_e = [0] * k
    for ni, oe in enumerate(elem_order):
        inv_e[oe] = ni

    if use_w:
        iw_new = [iw[oe] for oe in elem_order]
        off = 0
        ew_mask = [0] * k
        b2e: list[int] | tuple[int, ...] = []
        for i in range(k):
            w = iw_new[i]
            ew_mask[i] = ((1 << w) - 1) << off
            b2e.extend([i] * w)
            off += w
        full_w = (1 << off) - 1
        total_w = off
        remapped = []
        for j in range(m):
            wm = 0
            el_new = []
            for oe in s_elems[j]:
                ni = inv_e[oe]
                wm |= ew_mask[ni]
                el_new.append(ni)
            remapped.append((bit_cnt(wm), raw_sizes[j], wm, el_new))
    else:
        b2e = ID40
        full_w = all_k
        total_w = k
        remapped = []
        for j in range(m):
            wm = 0
            el_new = []
            for oe in s_elems[j]:
                ni = inv_e[oe]
                wm |= b_tbl[ni]
                el_new.append(ni)
            remapped.append((raw_sizes[j], raw_sizes[j], wm, el_new))

    # Sort subsets ascending by (dual weight, size) so MSB (m-1) is heaviest
    remapped.sort(key=lambda x: (x[0], x[1]))

    W = [x[0] for x in remapped]
    ws = [x[2] for x in remapped]
    inv_ws = [full_w ^ wm for wm in ws]
    s_el_new = [x[3] for x in remapped]

    # Dual top-k lower bound
    acc = 0
    dlb = 0
    for j in range(m - 1, -1, -1):
        acc += W[j]
        dlb += 1
        if acc >= total_w:
            break
    if dlb > lb:
        lb = dlb
    if lb >= ub:
        return ub

    pref_w = [0] * (m + 1)
    for j in range(m):
        pref_w[j + 1] = pref_w[j] + W[j]

    full_avail = b_tbl[m] - 1
    max_w_val = W[m - 1]
    hi_mask = [0] * (max_w_val + 1)
    idx_h = 0
    for v in range(max_w_val + 1):
        while idx_h < m and W[idx_h] < v:
            idx_h += 1
        hi_mask[v] = full_avail ^ (b_tbl[idx_h] - 1)

    E = [0] * k
    co_w = [0] * k
    for j in range(m):
        bj = b_tbl[j]
        wm = ws[j]
        for ni in s_el_new[j]:
            E[ni] |= bj
            co_w[ni] |= wm
    inv_co_w = [full_w ^ c for c in co_w]

    disj = [0] * m
    for j in range(m):
        ov = 0
        for ni in s_el_new[j]:
            ov |= E[ni]
        disj[j] = full_avail ^ ov

    pm0_w = 0
    if pack_lb >= 2:
        t = pm0_raw
        while t:
            oe = bit_len(t) - 1
            ni = inv_e[oe]
            if use_w:
                pm0_w |= ew_mask[ni] & -ew_mask[ni]
            else:
                pm0_w |= b_tbl[ni]
            t ^= b_tbl[oe]

    def solve1(wu: int, av: int) -> bool:
        if not av:
            return False
        rw = bit_cnt(wu)
        cm = av & E[b2e[bit_len(wu) - 1]] & E[b2e[bit_len(wu & -wu) - 1]]
        while cm:
            j = bit_len(cm) - 1
            if W[j] < rw:
                return False
            if not (wu & inv_ws[j]):
                return True
            cm ^= b_tbl[j]
        return False

    def solve2(wu: int, av: int) -> bool:
        if not av:
            return False
        rw = bit_cnt(wu)
        top = bit_len(av) - 1
        w_top = W[top]
        av1 = av ^ b_tbl[top]
        if av1:
            if w_top + W[bit_len(av1) - 1] < rw:
                return False
        elif w_top < rw:
            return False

        u0 = b2e[bit_len(wu) - 1]
        incomp = wu & inv_co_w[u0]
        if incomp:
            u1 = b2e[bit_len(incomp) - 1]
            if incomp & inv_co_w[u1]:
                return False
            a0 = av & E[u0]
            a1 = av & E[u1]
            if not a0 or not a1:
                return False
            if bit_cnt(a0) > bit_cnt(a1):
                a0, a1 = a1, a0
            max1 = W[bit_len(a1) - 1]
            need0 = rw - max1
            while a0:
                j0 = bit_len(a0) - 1
                if W[j0] < need0:
                    return False
                a0 ^= b_tbl[j0]
                w1 = wu & inv_ws[j0]
                if not w1:
                    return True
                r1w = bit_cnt(w1)
                if r1w > max1:
                    continue
                cm1 = a1 & E[b2e[bit_len(w1) - 1]] & E[b2e[bit_len(w1 & -w1) - 1]]
                while cm1:
                    j1 = bit_len(cm1) - 1
                    if W[j1] < r1w:
                        break
                    if not (w1 & inv_ws[j1]):
                        return True
                    cm1 ^= b_tbl[j1]
            return False

        need0 = rw - w_top
        if need0 > 0:
            if need0 > w_top:
                return False
            av &= hi_mask[need0]
        a0 = av & E[u0]
        cur_a = av
        zero_sl = rw == 2 * w_top
        while a0:
            j0 = bit_len(a0) - 1
            if W[j0] < need0:
                return False
            bj = b_tbl[j0]
            a0 ^= bj
            cur_a ^= bj
            w1 = wu & inv_ws[j0]
            if not w1:
                return True
            ca = (cur_a & disj[j0]) if zero_sl else cur_a
            if not ca:
                continue
            r1w = bit_cnt(w1)
            if r1w > W[bit_len(ca) - 1]:
                continue
            cm1 = ca & E[b2e[bit_len(w1) - 1]] & E[b2e[bit_len(w1 & -w1) - 1]]
            while cm1:
                j1 = bit_len(cm1) - 1
                if W[j1] < r1w:
                    break
                if not (w1 & inv_ws[j1]):
                    return True
                cm1 ^= b_tbl[j1]
        return False

    def solve3(wu: int, av: int) -> bool:
        if not av:
            return False
        rw = bit_cnt(wu)
        top = bit_len(av) - 1
        w_top = W[top]
        av1 = av ^ b_tbl[top]
        if av1:
            top1 = bit_len(av1) - 1
            max2 = w_top + W[top1]
            av2 = av1 ^ b_tbl[top1]
            max3 = (max2 + W[bit_len(av2) - 1]) if av2 else max2
        else:
            max2 = w_top
            max3 = w_top
        if max3 < rw:
            return False
        if pm0_w and bit_cnt(wu & pm0_w) > 3:
            return False

        need0 = rw - max2
        if need0 > 0:
            if need0 > w_top:
                return False
            av &= hi_mask[need0]
            if not av:
                return False

        u0 = b2e[bit_len(wu) - 1]
        c1 = wu & inv_co_w[u0]
        if c1:
            u1 = b2e[bit_len(c1) - 1]
            c2 = c1 & inv_co_w[u1]
            if c2:
                u2 = b2e[bit_len(c2) - 1]
                if c2 & inv_co_w[u2]:
                    return False
                a0 = av & E[u0]
                a1 = av & E[u1]
                a2 = av & E[u2]
                if not (a0 and a1 and a2):
                    return False
                n0, n1, n2 = bit_cnt(a0), bit_cnt(a1), bit_cnt(a2)
                if n0 > n1:
                    a0, a1, n0, n1 = a1, a0, n1, n0
                if n1 > n2:
                    a1, a2, n1, n2 = a2, a1, n2, n1
                if n0 > n1:
                    a0, a1 = a1, a0
                max_a2 = W[bit_len(a2) - 1]
                max_a12 = W[bit_len(a1) - 1] + max_a2
                n0_need = rw - max_a12
                while a0:
                    j0 = bit_len(a0) - 1
                    if W[j0] < n0_need:
                        return False
                    a0 ^= b_tbl[j0]
                    w1 = wu & inv_ws[j0]
                    if not w1:
                        return True
                    r1w = bit_cnt(w1)
                    if r1w > max_a12:
                        continue
                    n1_need = r1w - max_a2
                    t1 = a1
                    while t1:
                        j1 = bit_len(t1) - 1
                        if W[j1] < n1_need:
                            break
                        t1 ^= b_tbl[j1]
                        w2 = w1 & inv_ws[j1]
                        if not w2:
                            return True
                        r2w = bit_cnt(w2)
                        if r2w > max_a2:
                            continue
                        cm2 = a2 & E[b2e[bit_len(w2) - 1]] & E[b2e[bit_len(w2 & -w2) - 1]]
                        while cm2:
                            j2 = bit_len(cm2) - 1
                            if W[j2] < r2w:
                                break
                            if not (w2 & inv_ws[j2]):
                                return True
                            cm2 ^= b_tbl[j2]
                return False

            a0 = av & E[u0]
            a1 = av & E[u1]
            if not (a0 and a1):
                return False
            if bit_cnt(a0) > bit_cnt(a1):
                a0, a1 = a1, a0
            cur_a = av
            zero_sl = rw == 3 * w_top
            while a0:
                j0 = bit_len(a0) - 1
                if W[j0] < need0:
                    return False
                bj = b_tbl[j0]
                a0 ^= bj
                cur_a ^= bj
                w1 = wu & inv_ws[j0]
                if not w1:
                    return True
                if bit_cnt(w1) > max2:
                    continue
                if solve2(w1, (cur_a & disj[j0]) if zero_sl else cur_a):
                    return True
            return False

        a0 = av & E[u0]
        cur_a = av
        zero_sl = rw == 3 * w_top
        while a0:
            j0 = bit_len(a0) - 1
            if W[j0] < need0:
                return False
            bj = b_tbl[j0]
            a0 ^= bj
            cur_a ^= bj
            w1 = wu & inv_ws[j0]
            if not w1:
                return True
            if bit_cnt(w1) > max2:
                continue
            if solve2(w1, (cur_a & disj[j0]) if zero_sl else cur_a):
                return True
        return False

    def dfs(wu: int, av: int, budget: int) -> bool:
        if not av:
            return False
        rw = bit_cnt(wu)
        top = bit_len(av) - 1
        w_top = W[top]
        lo = top + 1 - budget
        if pref_w[top + 1] - (pref_w[lo] if lo > 0 else 0) < rw:
            return False
        if pm0_w and bit_cnt(wu & pm0_w) > budget:
            return False

        nb = budget - 1
        max_nb = pref_w[top + 1] - (pref_w[top + 1 - nb] if top + 1 - nb > 0 else 0)
        need0 = rw - max_nb
        if need0 > 0:
            if need0 > w_top:
                return False
            av &= hi_mask[need0]
            if not av:
                return False

        u0 = b2e[bit_len(wu) - 1]
        cm = av & E[u0]
        if not cm:
            return False

        # Dynamic packing probe: prunes > budget, picks tightest anchor, restricts av on exact packing
        pc = wu & inv_co_w[u0]
        if pc:
            best_cm = cm
            best_deg = bit_cnt(cm)
            pack_union = cm
            pk_cnt = 1
            while pc:
                pu = b2e[bit_len(pc) - 1]
                pk_cnt += 1
                if pk_cnt > budget:
                    return False
                pcm = av & E[pu]
                if not pcm:
                    return False
                pack_union |= pcm
                pd = bit_cnt(pcm)
                if pd < best_deg:
                    best_deg = pd
                    best_cm = pcm
                pc &= inv_co_w[pu]
            cm = best_cm
            if pk_cnt == budget:
                av &= pack_union

        zero_sl = rw == budget * w_top
        cur_a = av
        while cm:
            j = bit_len(cm) - 1
            if W[j] < need0:
                return False
            bj = b_tbl[j]
            cm ^= bj
            cur_a ^= bj
            w1 = wu & inv_ws[j]
            if not w1:
                return True
            if bit_cnt(w1) > max_nb:
                continue
            nxt_a = (cur_a & disj[j]) if zero_sl else cur_a
            if nb == 3:
                if solve3(w1, nxt_a):
                    return True
            else:
                if dfs(w1, nxt_a, nb):
                    return True
        return False

    limit = lb
    while limit < ub:
        if limit == 1:
            ok = solve1(full_w, full_avail)
        elif limit == 2:
            ok = solve2(full_w, full_avail)
        elif limit == 3:
            ok = solve3(full_w, full_avail)
        else:
            ok = dfs(full_w, full_avail, limit)
        if ok:
            return limit
        limit += 1
    return ub


def solve_instance(u: int, subs: list[int]) -> int:
    forced, rem, rsubs = reduce_root(u, subs)
    if forced < 0:
        return -1
    if not rem:
        return forced

    unvisited = rem
    total = forced
    n_r = len(rsubs)
    while unvisited:
        seed = unvisited & -unvisited
        comp_e = seed
        frontier = seed
        comp_s = []
        used = [False] * n_r
        while frontier:
            next_f = 0
            for idx in range(n_r):
                if not used[idx]:
                    s = rsubs[idx]
                    if s & frontier:
                        used[idx] = True
                        comp_s.append(s)
                        new_e = s & ~comp_e
                        if new_e:
                            comp_e |= new_e
                            next_f |= new_e
            frontier = next_f
        unvisited ^= comp_e
        if unvisited == 0 and total == forced:
            return forced + solve_component(comp_e, comp_s)
        total += solve_component(comp_e, comp_s)
    return total


def main() -> None:
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    files = [f for f in os.listdir(in_dir) if f.endswith(".in")]
    if not files:
        return
    in_name = files[0]
    in_path = os.path.join(in_dir, in_name)
    out_path = os.path.join(out_dir, in_name[:-3] + ".out")

    fd = os.open(in_path, os.O_RDONLY)
    chunks = []
    while True:
        chunk = os.read(fd, 131072)
        if not chunk:
            break
        chunks.append(chunk)
    os.close(fd)
    data = b"".join(chunks)

    ints = list(map(int, data.split()))
    p = 0
    t_cases = ints[p]
    p += 1
    out_lines = []
    b_tbl = BIT
    for _ in range(t_cases):
        u = ints[p]
        m = ints[p + 1]
        p += 2
        subs = []
        for _ in range(m):
            k = ints[p]
            p += 1
            if k:
                mask = 0
                end = p + k
                while p < end:
                    mask |= b_tbl[ints[p]]
                    p += 1
                subs.append(mask)
        out_lines.append(str(solve_instance(u, subs)))

    out_bytes = ("\n".join(out_lines) + "\n").encode("ascii")
    ofd = os.open(out_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(ofd, out_bytes)
    os.close(ofd)
    os._exit(0)


if __name__ == "__main__":
    main()
