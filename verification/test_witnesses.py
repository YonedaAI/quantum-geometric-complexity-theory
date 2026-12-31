"""Check the printed witnesses. Lean proves minimality for the first two list sizes."""
from itertools import permutations, product
from pathlib import Path
import re
import unittest

from research.observations import frames, literal


def sat(word):
    """Decode both layers of the CNF and try all assignments on the names it uses."""
    clauses = [[literal(x) for _, _, x in frames(c)] for _, _, c in frames(word)]
    names = sorted({var for clause in clauses for var, _ in clause})
    for values in product((False, True), repeat=len(names)):
        assignment = dict(zip(names, values))
        if all(any(assignment[var] == sign for var, sign in clause) for clause in clauses):
            return True
    return False


def tag(bits):
    return ''.join('1' + x for x in bits)


def frame(bits):
    return tag(bits) + '0'


def field(bits):
    _, stop, value = next(frames(bits), (0, 0, ''))
    return value, bits[stop:]


def symbol(bits):
    return len(bits) - 1 if bits else None


def machine(bits):
    """Decode just the zero-work, right-or-stay fragment used in the examples."""
    body, _ = field(bits)
    work, body = field(body)
    initial, body = field(body)
    rows = {}
    for _, _, raw in frames(body):
        key, action = field(raw)
        state, key = field(key)
        scan, symbols = field(key)
        move, action = field(action)
        edits, action = field(action)
        output, target = field(action)
        if work or symbols or edits or move.startswith('0'):
            raise ValueError("outside the witness fragment")
        rows.setdefault((len(state), symbol(scan)), (bool(move), symbol(output), symbol(target)))
    return len(initial), rows


def run(program, word, limit):
    state, rows = program
    position, output = 0, []
    for _ in range(limit):
        scan = int(word[position]) if position < len(word) else None
        right, emitted, state = rows.get((state, scan), (False, None, None))
        if emitted is not None:
            output.append(emitted)
        if state is None:
            return output == [1]
        position += right
    raise AssertionError("witness did not halt within the stated limit")


def encode_row(state, scan, motion, emitted, target):
    """Encode a row from the manuscript tables, omitting final terminators."""
    key = tag('0' * state) if scan is None else frame('0' * state) + tag('0' * (scan + 1))
    out = '' if emitted is None else '0' * (emitted + 1)
    target = '' if target is None else '0' * (target + 1)
    last = frame(out) + target if target else tag(out)
    return frame(key) + frame('1' if motion else '') + frame('') + last


class Witnesses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.paper = (root / 'paper/fifth.tex').read_text()
        cls.fourth = (root / 'paper/fourth.tex').read_text()
        cls.spec = (root / 'verification/challenges/Extension.lean').read_text()

    def check_words(self, program, horizon, limit=6):
        for n in range(horizon + 1):
            for letters in product('01', repeat=n):
                word = ''.join(letters)
                with self.subTest(word=word):
                    self.assertEqual(run(program, word, limit), sat(word))

    def test_first_two_list_sizes(self):
        a, b = map(int, re.search(r'if m < 2 then (\d+) else (\d+)', self.spec).groups())
        self.assertEqual(list(map(int, re.findall(r' [AB]=(\d+)', self.paper))), [a, b])
        # The high bit of the one-based index is implicit. The payload is little-endian.
        short, long = (bin(i)[3:][::-1] for i in (a, b))
        self.assertEqual((len(short), len(long)), (32, 160))
        self.check_words(machine(short), 1)
        self.check_words(machine(long), 3)
        d = '0001010'
        e, f = frame('01010') + '11001010000', frame('10') + '0000'
        self.assertEqual(short, tag('00' + tag(d)))
        orders = [tag('00' + frame(x) + frame(y) + tag(z)) for x, y, z in permutations((d, e, f))]
        self.assertEqual(long, orders[0])
        self.assertEqual(long, min(orders, key=lambda bits: int(bits[::-1], 2)))

    def printed_program(self, section, rows, length):
        table = section.split(r'\begin{tabular}{ccccc}')[1].split(r'\end{tabular}')[0]
        raw = []
        for line in table.splitlines():
            if not line[:1].isdigit():
                continue
            state, scan, move, out, target = line.removesuffix(r'\\').split(' & ')
            self.assertIn(move, ('stay', 'right'))
            raw.append(encode_row(int(state), None if scan == 'blank' else int(scan),
                                  move == 'right', None if out == '---' else int(out),
                                  None if target == 'halt' else int(target)))
        self.assertEqual(len(raw), rows)
        bits = tag(frame('') + frame('0') + ''.join(map(frame, raw[:-1])) + tag(raw[-1]))
        self.assertEqual(len(bits), length)
        return machine(bits)

    def test_printed_four_bit_table(self):
        program = self.printed_program(self.fourth, 5, 396)
        self.check_words(program, 4, limit=5)

    def test_printed_five_bit_table(self):
        program = self.printed_program(self.paper, 7, 492)
        self.check_words(program, 5)
        # The sixth bit starts a new, empty clause. The program has already halted.
        for word in ('10100', '101000'):
            self.assertTrue(run(program, word, 3))
        self.assertTrue(sat('10100'))
        self.assertFalse(sat('101000'))
