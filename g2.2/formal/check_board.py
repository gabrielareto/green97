"""Direct integer cross-check by actual sum and difference keys, independently of offsets."""
from fractions import Fraction


def check(n):
    m = n // 4
    a = [1]*m + [-1]*m + [0]*(n % 4) + [-1]*m + [1]*m
    totals, columns, entries = {}, [0]*n, 0
    for i, x in enumerate(a):
        row = 0
        for j, y in enumerate(a):
            w = 16 - x*y
            if not 15 <= w <= 17:
                raise ArithmeticError((i, j, w))
            entries += 1
            row += w
            columns[j] += w
            for key in (('+', i+j), ('-', i-j)):
                totals[key] = totals.get(key, 0) + w
        if row != 16*n:
            raise ArithmeticError(('row', n, i))
    if entries != n*n or len(totals) != 4*n-2 or set(columns) != {16*n}:
        raise ArithmeticError(('coverage', n))
    s = max(totals.values())
    if 2*s > 31*n:
        raise ArithmeticError(('load', n, s))
    return Fraction(s, 16*n)


if __name__ == '__main__':
    data = {n: check(n) for n in range(4, 257)}
    peak = max(data.values())
    print('Sizes 4..256. Cells', sum(n*n for n in data),
          'diagonal classes', sum(4*n-2 for n in data))
    print('Maximum normalized load', peak, 'attained at', [n for n in data if data[n] == peak])
    print('PASS')
