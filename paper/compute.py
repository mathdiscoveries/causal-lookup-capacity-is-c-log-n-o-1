"""Evaluate the constants, the example and the table of the paper."""

# Standard Library
import math

# First Party
from ouropen_emit import Emitter


def average(d, beta):
    """Average of exp(beta <x,y>) over a uniform unit vector y."""
    total = term = 1.0
    k = 0
    while term > 1e-17 * total:
        k += 1
        term *= beta * beta / (4 * k * (d / 2 + k - 1))
        total += term
    return total


def capacity(d, beta):
    """The constant C and the additive term B."""
    c = math.exp(beta) / average(d, beta)
    return c, 1 + c * (2 * beta + d / 4)


def last(holds):
    """Largest n with holds(n), where holds is true exactly up to some n."""
    high = 1
    while holds(high):
        high *= 2
    low = high // 2
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (mid, high) if holds(mid) else (low, mid)
    return low


def lead_total(beta, n, span, lead):
    """Total for keys on an arc of the circle and queries a fixed angle ahead."""
    total = below = 0.0
    for m in range(n):
        angle = lead + span * m / (n - 1)
        below += math.exp(beta * (math.cos(angle) - math.cos(lead)))
        total += 1 / below
    return total


def floor_text(x, digits):
    """Decimal text of x, cut and not rounded."""
    scale = 10**digits
    return f'{math.floor(x * scale) / scale:.{digits}f}'


def main():
    out = Emitter()

    c, b = capacity(2, 20)
    total = lead_total(20, 150, 4, 1)
    line = 1 + c * math.log(150)
    out.check('example', abs(total - 57.092) < 1e-3, str(total))
    out.check('reference', abs(line - 56.810) < 1e-3, str(line))
    out.emit('exampleTotal', f'{total:.3f}', note='Total of the example')
    out.emit('exampleLine', f'{line:.3f}', note='1 + C log 150')
    out.emit('exampleConst', f'{c:.3f}', note='C for d = 2, beta = 20')

    # Energy on the disc: mix the uniform law on the circle with its center.
    energy, cross = 1 / c, math.exp(-10)
    mixed = (energy - cross**2) / (1 + energy - 2 * cross)
    out.emit('discConst', floor_text(1 / mixed, 1),
             note='Lower bound for 1/E of the disc, cut to one decimal')
    out.check('disc above circle', 1 / mixed > c)

    rows = []
    for d, beta in ((2, 5), (3, 5), (8, 8), (16, 10), (64, 20)):
        c, b = capacity(d, beta)
        sure = last(lambda n: c * math.log1p(n / c) >= .9 * n)
        most = last(lambda n: c * math.log(n) + b >= .9 * n)
        bound = 2 * c / .9 * (math.log(2 * c / .9) - 1) + 2 * b / .9
        out.check(f'closed form {d} {beta}', most <= bound,
                  f'{most} <= {bound}')
        out.check(f'order {d} {beta}', sure <= c / .9 <= most)
        rows.append((d, beta, c, sure, math.floor(c / .9), most))

    def show(x, cut=round):
        """Integers in full, or three digits rounded by cut."""
        if x < 1e5:
            return f'{x:,}'.replace(',', '{,}')
        unit = 10**(math.floor(math.log10(x)) - 2)
        lead = cut(x / unit)
        power = math.floor(math.log10(lead * unit))
        text = rf'{lead * unit / 10**power:.2f}\cdot10^{{{power}}}'
        kept = {math.floor: lead * unit <= x, math.ceil: lead * unit >= x}
        out.check(f'rounding {x}', kept.get(cut, True))
        return text

    def real(x):
        return f'{x:.2f}' if x < 1e3 else show(round(x))

    out.emit_table('limits', '\n'.join(
        rf'${d}$ & ${beta}$ & ${real(c)}$ & ${show(low, math.floor)}$'
        rf' & ${show(mid, math.ceil)}$ & ${show(top, math.ceil)}$ \\'
        for d, beta, c, low, mid, top in rows))
    print(rows)
    out.save()


if __name__ == '__main__':
    main()
