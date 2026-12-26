"""Recomputes the witness list `wit` of lean/Stanley/Cover.lean and compares it with the file.
Every pair of four squares gets an axis and a direction (4^6 = 4096 cases). Without a 3-cycle, one of eleven shapes occurs."""
import itertools, os, re
SH = ["Y01 Y23", "X01 X12 X23", "Y01 Y02 Y30", "X01 X02 X30 Y12 Y23", "X01 X02 X13 Y12 Y23", "X01 X12 Y03 Y13 Y23",
      "X01 X02 X30 Y13 Y32", "X01 X12 X13 Y23", "X01 X03 X12 X32 Y13", "X01 X03 X12 Y13 Y23", "X01 X02 X03 Y12 Y23"]
sh = [[(16 if e[0] == 'Y' else 0) + 4 * int(e[1]) + int(e[2]) for e in v.split()] for v in SH]
perms = list(itertools.permutations(range(4)))
def ent(w):
    k, p, rx, ry = w // 96, perms[w // 4 % 24], w // 2 % 2, w % 2
    out = set()
    for c in sh[k]:
        ax, i, j = c // 16, p[c // 4 % 4], p[c % 4]
        out.add(ax * 16 + (4 * j + i if (ry if ax else rx) else 4 * i + j))
    return out
EN = [ent(w) for w in range(96 * 11)]
P = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
wit = []
for n in range(4096):
    E = {[4 * i + j, 4 * j + i, 16 + 4 * i + j, 16 + 4 * j + i][n // 4 ** t % 4] for t, (i, j) in enumerate(P)}
    cyc = any({a * 16 + 4 * i + j, a * 16 + 4 * j + k, a * 16 + 4 * k + i} <= E for a in (0, 1) for i in range(4) for j in range(4) for k in range(4))
    wit.append(2000 if cyc else next(w for w in range(1056) if EN[w] <= E))
txt = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Stanley', 'Cover.lean')).read()
lean = [int(z) for z in re.findall(r'\d+', txt[txt.index('def wit'):txt.index('set_option maxRecDepth')])]
print('cases without a 3-cycle:', sum(w != 2000 for w in wit), ' same as Cover.lean:', wit == lean)
