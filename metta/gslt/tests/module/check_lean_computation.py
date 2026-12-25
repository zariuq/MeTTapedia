"""Ask the kernel generated from LeanComputation.module about functions.

Which functions compute an operation on numbers?  Every one is written with recursors.  A right one must be found to
compute its operation, also where the library has two tests and the hints for both stand there.  A wrong one differs
from a right one in one place: at the numbers given it has the value given, which is not that of the operation, and it
must not be found to compute it, not even when a hint says of a wrong function that it serves for an operation.

What do such functions give at numbers, also at long ones?  Which functions are equal at a type?  Every wrong equation
stands beside a right one that differs from it in one place."""

import argparse
import itertools
import math
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

from check_lean_inductive import variants
from lean_inductive_proofs import Library, app, free, place, text
import page_programs

LIBRARY = '''
Nat zero succ : Inductive 1 Large Recursive.
  Former Type ^Nat.  Where.  Constructor Nat.  Constructor (Nat -> Nat).  Complete.  Done

Bool false true : Inductive 1 Large NonRecursive.
  Former Type ^Bool.  Where.  Constructor Bool.  Constructor Bool.  Complete.  Done

True intro : Inductive 0 WithK Large NonRecursive.
  Former Prop ^True.  Where.  Structure WithEta.  Constructor True.  Complete.  Done

False : Inductive 0 Large NonRecursive.
  Former Prop ^False.  Where.  Complete.  Done

Bound any : Inductive 0 WithK Large NonRecursive.
  Parameter Nat ^x.  Parameter Nat ^n.  Former Prop ^Bound.  Where.
    Structure WithEta.  Constructor Bound.  Complete.  Done

Two mk : Inductive 1 Large NonRecursive.
  Former Type ^Two.  Where.  Structure WithEta.  Constructor (Nat -> Nat -> Two).  Complete.  Done

Not (P : Prop) : Prop := P -> False

Known no yes : Inductive 1 Large NonRecursive.
  Parameter Prop ^P.  Former Type ^Known.  Where.
    Constructor (Not P -> Known).  Constructor (P -> Known).  Complete.  Done

Holds (b : Bool) : Prop := Bool.rec.{1} (fun (c : Bool) => Prop) False True b

holds (b : Bool) : Known (Holds b) := Bool.rec.{1} (fun (c : Bool) => Known (Holds c))
  (Known.no (Holds Bool.false) (fun (q : False) => q)) (Known.yes (Holds Bool.true) True.intro) b

choose (U : Type) (P : Prop) (d : Known P) (t : P -> U) (e : Not P -> U) : U :=
  Known.rec.{1} P (fun (c : Known P) => U) e t d

Unit star : Inductive 1 Large NonRecursive.
  Former Type ^Unit.  Where.  Structure WithEta.  Constructor Unit.  Complete.  Done

same (U : Type) : Type := U

itself (x : Nat) : Nat := x

Family (b : Bool) : Type := Bool.rec.{2} (fun (c : Bool) => Type) Nat Unit b

element (b : Bool) : Family b := Bool.rec.{1} (fun (c : Bool) => Family c) Nat.zero Unit.star b
'''

one, two, three = 'Nat.succ Nat.zero', '(Nat.succ (Nat.succ Nat.zero))', '(Nat.succ (Nat.succ (Nat.succ Nat.zero)))'


def by_second(start, step):
    """A function of n and m by recursion on m; r is the value before"""
    return f' (n m : Nat) : Nat := Nat.rec.{{1}} (fun (i : Nat) => Nat) ({start}) (fun (k r : Nat) => {step}) m'


def cells(name, table):
    """A test of n and m by recursion on both"""
    first, second, third, fourth = table
    return f'''{name} (n m : Nat) : Bool := Nat.rec.{{1}} (fun (i : Nat) => Nat -> Bool)
      (fun (m : Nat) => Nat.rec.{{1}} (fun (i : Nat) => Bool) {first} (fun (k : Nat) (b : Bool) => {second}) m)
      (fun (k : Nat) (r : Nat -> Bool) (m : Nat) =>
        Nat.rec.{{1}} (fun (i : Nat) => Bool) {third} (fun (k : Nat) (b : Bool) => {fourth}) m) n m'''


def subtracting(name, none, end, again):
    """Division and remainder: as many rounds as x and one more, each with a proof that the rounds suffice"""
    return f'''{name}Go : (y : Nat) -> Bound Nat.zero y -> (n x : Nat) -> Bound x n -> Nat :=
      fun (y : Nat) (p : Bound Nat.zero y) (n : Nat) => Nat.rec.{{1}} (fun (n : Nat) => (x : Nat) -> Bound x n -> Nat)
        (fun (x : Nat) (q : Bound x Nat.zero) => Nat.zero)
        (fun (n : Nat) (r : (x : Nat) -> Bound x n -> Nat) (x : Nat) (q : Bound x (Nat.succ n)) =>
          Bool.rec.{{1}} (fun (b : Bool) => Nat) ({end}) ({again}) (atMost y x)) n

    {name} (x y : Nat) : Nat := Bool.rec.{{1}} (fun (b : Bool) => Nat) ({none})
      ({name}Go y (Bound.any Nat.zero y) (Nat.succ x) x (Bound.any x (Nat.succ x))) (atMost ({one}) y)'''


def paired(name, rounds, body, start='Two.mk x y', table=''):
    """A loop over pairs of numbers; it may have a table of truth values as its first argument"""
    t, T, given = (' (t : Bool -> Bool -> Bool)', 'By', ' t') if table else ('', '', '')
    whole = f'''

    {name} : Nat -> Nat -> Nat := {name}By {table}''' if table else ''
    return f'''{name}Go{t} : (n : Nat) -> (p : Two) -> Bound (Two.1 p) n -> Nat := fun (n : Nat) =>
      Nat.rec.{{1}} (fun (n : Nat) => (p : Two) -> Bound (Two.1 p) n -> Nat)
        (fun (p : Two) (q : Bound (Two.1 p) Nat.zero) => Nat.zero)
        (fun (n : Nat) (r : (p : Two) -> Bound (Two.1 p) n -> Nat) (p : Two) (q : Bound (Two.1 p) (Nat.succ n)) =>
          {body}) n

    {name}{T}{t} (x y : Nat) : Nat :=
      {name}Go{given} ({rounds}) ({start}) (Bound.any (Two.1 ({start})) ({rounds})){whole}'''


def divisor(name, rounds='Nat.succ x', end='Two.2 p', again=('mod (Two.2 p) (Nat.succ k)', 'Nat.succ k')):
    return paired(name, rounds, f'''Nat.rec.{{1}} (fun (i : Nat) => Nat) ({end})
            (fun (k i : Nat) => r (Two.mk ({again[0]}) ({again[1]})) (Bound.any ({again[0]}) n)) (Two.1 p)''')


def digits(name, table, rounds='Nat.succ x', start='Two.mk x y', left='Two.2 p', right='Nat.succ k', odd=('k', 'l'),
           half=('k', 'l'), digit='Nat.succ (add (AGAIN) (AGAIN))'):
    """An operation on the digits of two numbers, given by the one on truth values that `table` names"""
    def choice(b, yes, no):
        return (f'choose Nat (Holds ({b})) (holds ({b})) (fun (h : Holds ({b})) => {yes}) '
                f'(fun (h : Not (Holds ({b}))) => {no})')

    def last(k): return f'(equal (mod (Nat.succ {k}) {two}) ({one}))'

    def halved(k): return f'div (Nat.succ {k}) {two}'
    again = f'r (Two.mk ({halved(half[0])}) ({halved(half[1])})) (Bound.any ({halved(half[0])}) n)'
    return paired(name, rounds, f'''Nat.rec.{{1}} (fun (i : Nat) => Nat)
            ({choice(f't Bool.false Bool.true', left, 'Nat.zero')})
            (fun (k i : Nat) => Nat.rec.{{1}} (fun (i : Nat) => Nat)
              ({choice(f't Bool.true Bool.false', right, 'Nat.zero')})
              (fun (l j : Nat) => {choice(f't {last(odd[0])} {last(odd[1])}', digit, 'add (AGAIN) (AGAIN)')})
              (Two.2 p)) (Two.1 p)'''.replace('AGAIN', again), start, table)


def halving(name, start='Nat.zero', end='Nat.zero', test=f'atMost {two} x', again=f'Nat.succ (r (div x {two}))'):
    return f'''{name} (n : Nat) : Nat := Nat.rec.{{1}} (fun (i : Nat) => Nat -> Nat) (fun (x : Nat) => {start})
      (fun (i : Nat) (r : Nat -> Nat) (x : Nat) =>
        Bool.rec.{{1}} (fun (b : Bool) => Nat) ({end}) ({again}) ({test})) n n'''


def looking_first(name, test='atMost m (Nat.succ k)', smaller='Nat.succ k'):
    return f'''{name} (n m : Nat) : Nat := Nat.rec.{{1}} (fun (i : Nat) => Nat) Nat.zero
      (fun (k r : Nat) => Bool.rec.{{1}} (fun (b : Bool) => Nat) ({smaller}) (mod (Nat.succ k) m) ({test})) n'''


false, true = 'Bool.false', 'Bool.true'
OPERATIONS = {
    'Pred': lambda n: max(n - 1, 0), 'Add': lambda n, m: n + m, 'Sub': lambda n, m: max(n - m, 0),
    'Mul': lambda n, m: n * m, 'Pow': lambda n, m: n ** m, 'Equal': lambda n, m: n == m,
    'AtMost': lambda n, m: n <= m, 'ShiftLeft': lambda n, m: n << m, 'ShiftRight': lambda n, m: n >> m,
    'Div': lambda n, m: n // m if m else 0, 'Mod': lambda n, m: n % m if m else n,
    'Log': lambda n: max(n.bit_length() - 1, 0), 'Gcd': math.gcd, 'And': lambda n, m: n & m,
    'Or': lambda n, m: n | m, 'Xor': lambda n, m: n ^ m, 'But': lambda n, m: n & ~m}

# The operations on digits by what they make of 0 and 1, of 1 and 0, and of 1 and 1
DIGITS = {'And': 'Off Off On', 'Or': 'On On On', 'Xor': 'On On Off', 'But': 'Off On Off'}

# The right functions in an order in which each uses only those before it.
RIGHT = [
    ('Pred', 'pred (n : Nat) : Nat := Nat.rec.{1} (fun (i : Nat) => Nat) Nat.zero (fun (k r : Nat) => k) n'),
    ('Add', 'add' + by_second('n', 'Nat.succ r')),
    ('Sub', 'sub' + by_second('n', 'pred r')),
    ('Mul', 'mul' + by_second('Nat.zero', 'add r n')),
    ('Pow', 'pow' + by_second(one, 'mul r n')),
    ('Equal', cells('equal', (true, false, false, 'r k'))),
    ('AtMost', cells('atMost', (true, true, false, 'r k'))),
    ('Div', subtracting('div', 'Nat.zero', 'Nat.zero', 'Nat.succ (r (sub x y) (Bound.any (sub x y) n))')),
    ('Mod', subtracting('mod', 'x', 'x', 'r (sub x y) (Bound.any (sub x y) n)')),
    ('Mod', looking_first('modFirst')),
    ('ShiftLeft', f"""shiftLeft (n m : Nat) : Nat := Nat.rec.{{1}} (fun (i : Nat) => Nat -> Nat) (fun (n : Nat) => n)
       (fun (k : Nat) (r : Nat -> Nat) (n : Nat) => r (mul {two} n)) m n"""),
    ('ShiftRight', 'shiftRight' + by_second('n', f'div r {two}')),
    ('Log', halving('log')),
    ('Gcd', divisor('gcd')),
    (None, """both (a b : Bool) : Bool := Bool.rec.{1} (fun (c : Bool) => Bool) Bool.false b a"""),
    (None, """either (a b : Bool) : Bool := Bool.rec.{1} (fun (c : Bool) => Bool) b Bool.true a"""),
    (None, """other (a b : Bool) : Bool := Bool.rec.{1} (fun (c : Bool) => Bool) b
       (Bool.rec.{1} (fun (c : Bool) => Bool) Bool.true Bool.false b) a"""),
    (None, """only (a b : Bool) : Bool := Bool.rec.{1} (fun (c : Bool) => Bool) Bool.false
       (Bool.rec.{1} (fun (c : Bool) => Bool) Bool.true Bool.false b) a"""),
    ('And', digits('land', 'both')),
    ('Or', digits('lor', 'either')),
    ('Xor', digits('xor', 'other')),
    ('But', digits('but', 'only')),
]

# Two right tests in one library: another function than those above goes by the second one.
SECOND = [
    ('AtMost', """atMost2 (n m : Nat) : Bool := Nat.rec.{1} (fun (i : Nat) => Nat -> Bool)
       (fun (m : Nat) => Bool.true)
       (fun (k : Nat) (r : Nat -> Bool) (m : Nat) =>
         Nat.rec.{1} (fun (i : Nat) => Bool) Bool.false (fun (k : Nat) (b : Bool) => r k) m) n m"""),
    ('Equal', """equal2 (n m : Nat) : Bool :=
       Bool.rec.{1} (fun (b : Bool) => Bool) Bool.false (atMost2 m n) (atMost2 n m)"""),
    ('Log', halving("log2", test=f"atMost2 {two} x")),
    ('Mod', looking_first("modFirst2", test="atMost2 m (Nat.succ k)")),
    ('Gcd', divisor("gcd2", rounds="""Bool.rec.{1} (fun (b : Bool) => Nat) x (Nat.succ x)
       (equal2 (Nat.succ x) (Nat.succ x))""")),
]

# Wrong ones, with numbers at which each differs from the operation, and its value there.
WRONG = [
    ('Pred', 'one below nothing',
     'f (n : Nat) : Nat := Nat.rec.{1} (fun (i : Nat) => Nat) (Nat.succ Nat.zero) (fun (k r : Nat) => k) n', (0,), 1),
    ('Pred', 'the value before',
     'f (n : Nat) : Nat := Nat.rec.{1} (fun (i : Nat) => Nat) Nat.zero (fun (k r : Nat) => r) n', (2,), 0),
    ('Add', 'the second number at the start', 'f' + by_second('m', 'Nat.succ r'), (1, 0), 0),
    ('Add', 'the number of the round', 'f' + by_second('n', 'Nat.succ k'), (1, 1), 1),
    ('Sub', 'an addition', 'f' + by_second('n', 'Nat.succ r'), (1, 1), 2),
    ('Sub', 'the numbers exchanged', 'f (n m : Nat) : Nat := sub m n', (0, 1), 1),
    ('Mul', 'the other number added', 'f' + by_second('Nat.zero', 'add r m'), (2, 1), 1),
    ('Mul', 'one at the start', 'f' + by_second(one, 'add r n'), (0, 0), 1),
    ('Pow', 'the other number multiplied', 'f' + by_second(one, 'mul r m'), (3, 1), 1),
    ('Pow', 'nothing at the start', 'f' + by_second('Nat.zero', 'mul r n'), (0, 0), 0),
    ('Equal', 'nothing is not nothing', cells('f', (false, false, false, 'r k')), (0, 0), False),
    ('Equal', 'less or equal', cells('f', (true, true, false, 'r k')), (0, 1), True),
    ('Equal', 'only one of them is nothing', cells('f', (true, false, true, 'r k')), (1, 0), True),
    ('AtMost', 'less', cells('f', (false, true, false, 'r k')), (0, 0), False),
    ('AtMost', 'at least', cells('f', (true, false, true, 'r k')), (0, 1), False),
    ('AtMost', 'always after the first round', cells('f', (true, true, false, true)), (2, 1), True),
    ('ShiftLeft', 'three times', f"""f (n m : Nat) : Nat := Nat.rec.{{1}} (fun (i : Nat) => Nat -> Nat)
       (fun (n : Nat) => n) (fun (k : Nat) (r : Nat -> Nat) (n : Nat) => r (mul {three} n)) m n""", (1, 1), 3),
    ('ShiftRight', 'the last digit', 'f' + by_second('n', f'mod r {two}'), (2, 1), 0),
    ('ShiftRight', 'a third', 'f' + by_second('n', f'div r {three}'), (2, 1), 0),
    ('Div', 'by nothing',
     subtracting('f', 'x', 'Nat.zero', 'Nat.succ (r (sub x y) (Bound.any (sub x y) n))'), (1, 0), 1),
    ('Div', 'not counted',
     subtracting('f', 'Nat.zero', 'Nat.zero', 'r (sub x y) (Bound.any (sub x y) n)'), (1, 1), 0),
    ('Div', 'the subtraction exchanged',
     subtracting('f', 'Nat.zero', 'Nat.zero', 'Nat.succ (r (sub y x) (Bound.any (sub y x) n))'), (2, 1), 1),
    ('Mod', 'by nothing', subtracting('f', 'Nat.zero', 'x', 'r (sub x y) (Bound.any (sub x y) n)'), (1, 0), 0),
    ('Mod', 'nothing left', subtracting('f', 'x', 'Nat.zero', 'r (sub x y) (Bound.any (sub x y) n)'), (1, 2), 0),
    ('Mod', 'the test exchanged', looking_first('f', test='atMost (Nat.succ k) m'), (2, 1), 2),
    ('Mod', 'one less where it is smaller', looking_first('f', smaller='k'), (1, 2), 0),
    ('Log', 'one at the start', halving('f', start=one), (0,), 1),
    ('Log', 'one at the end', halving('f', end=one), (1,), 1),
    ('Log', 'the test exchanged', halving('f', test=f'atMost x {two}'), (3,), 0),
    ('Log', 'a third', halving('f', again=f'Nat.succ (r (div x {three}))'), (4,), 1),
    ('Gcd', 'one round too few', divisor('f', rounds='x'), (1, 0), 0),
    ('Gcd', 'the first number at the end', divisor('f', end='Two.1 p'), (0, 1), 0),
    ('Gcd', 'the remainder exchanged', divisor('f', again=('mod (Nat.succ k) (Two.2 p)', 'Nat.succ k')), (2, 3), 2),
    ('Gcd', 'the pair exchanged', divisor('f', again=('Nat.succ k', 'mod (Two.2 p) (Nat.succ k)')), (1, 0), 0),
    ('And', 'the table of or', digits('f', 'either'), (0, 1), 1),
    ('Or', 'the table of the other', digits('f', 'other'), (1, 1), 0),
    ('Or', 'one round too few', digits('f', 'either', rounds='x'), (1, 2), 1),
    ('Or', 'the digit is not set', digits('f', 'either', digit='add (AGAIN) (AGAIN)'), (1, 1), 0),
    ('Xor', 'one half of the other number', digits('f', 'other', half=('k', 'k')), (1, 2), 1),
    ('Xor', 'one digit of the other number', digits('f', 'other', odd=('k', 'k')), (1, 2), 2),
    ('But', 'the numbers exchanged', digits('f', 'only', start='Two.mk y x'), (0, 1), 1),
    ('But', 'the digits exchanged', digits('f', 'only', odd=('l', 'k')), (1, 2), 0),
    ('But', 'the halves exchanged', digits('f', 'only', half=('l', 'k')), (1, 2), 3),
]
WRONG = [(operation, re.sub(r'\bf(Go|By)?\b', rf'wrong{n}\1', source), what, numbers, value)
         for n, (operation, what, source, numbers, value) in enumerate(WRONG)]

# Functions that would be right if the other function were what a hint says.
MISLED = [
    ('Sub', 'Pred', 'g', 'the number itself as the one before',
     'g (n : Nat) : Nat := n\n\nf' + by_second('n', 'g r'), (1, 1), 1),
    ('Mul', 'Add', 'g', 'one too many at each addition',
     'g' + by_second('Nat.succ n', 'Nat.succ r') + '\n\nf' + by_second('Nat.zero', 'g r n'), (1, 1), 2),
    ('ShiftRight', 'Div', 'sub', 'a subtraction for the division', 'f' + by_second('n', f'sub r {two}'), (2, 1), 0),
    ('Log', 'AtMost', 'g', 'less for at most',
     cells('g', (false, true, false, 'r k')) + '\n\n' + halving('f', test=f'g {two} x'), (2,), 0),
    ('Gcd', 'Mod', 'sub', 'a subtraction for the remainder',
     divisor('f', again=('sub (Two.2 p) (Nat.succ k)', 'Nat.succ k')), (1, 3), 0),
]
MISLED = [(operation, meant, *(re.sub(r'\b([fg])(Go)?\b', rf'misled{n}\1\2', part) for part in (other, source)),
           what, numbers, value) for n, (operation, meant, other, what, source, numbers, value) in enumerate(MISLED)]


# What the right functions give at numbers; n7 is the number 7.  The right one of two values is the first.
NUMBERS = [
    'pred n1000 = n[999 | 1000]', 'pred n0 = n[0 | 1]',
    'add n99999999999999999999 n1 = n[100000000000000000000 | 100000000000000000001]',
    'sub n1000000000000 n1 = n[999999999999 | 1000000000001]', 'sub n5 n7 = n[0 | 2]',
    'mul n1000000007 n998244353 = n[998244359987710471 | 998244359987710470]',
    'pow n2 n100 = n[1267650600228229401496703205376 | 200]', 'pow n0 n0 = n[1 | 0]',
    'div n1000000000000 n7 = n[142857142857 | 142857142858]', 'div n5 n0 = n[0 | 5]',
    'mod n1000000000000 n7 = n[1 | 2]', 'mod n5 n0 = n[5 | 0]', 'modFirst n1000000000000 n7 = n[1 | 2]',
    'shiftLeft n3 n50 = n[3377699720527872 | 150]', 'shiftRight n3377699720527873 n50 = n[3 | 4]',
    'log n8 = n[3 | 4]', 'log n0 = n[0 | 1]', 'gcd n1000000007 n998244353 = n[1 | 2]',
    'gcd n123456789012 n1000000 = n[4 | 12]', 'land n12 n10 = n[8 | 14]', 'lor n12 n10 = n[14 | 8]',
    'xor n12 n10 = n[6 | 14]', 'but n12 n10 = n[4 | 2]',
    'equal n1000000000000 n1000000000000 = Bool.[true | false]',
    'equal n1000000000000 n1000000000001 = Bool.[false | true]',
    'atMost n1000000000000 n999999999999 = Bool.[false | true]', 'atMost n7 n1000000000000 = Bool.[true | false]',
    # the remainder of a power, where the power itself is too long to be written
    'mod (pow n3 n1000000000000) n1000000007 = n[570188345 | 570188344]', 'mod (pow n3 n5) n0 = n[243 | 0]',
    'mod (pow n3 n1000000000000) n1 = n[0 | 1]', 'mod (pow n0 n0) n5 = n[1 | 0]',
    'mod (pow n0 n1000000000000) n5 = n[0 | 1]',
    'mod (itself (pow (itself n2) n1000000000000)) (add n3 n4) = n[2 | 1]', 'mod (mul n3 n5) n7 = n[1 | 5]',
]

# Equations between functions, right with the first alternative and wrong with the second.
EQUATIONS = [
    ('the domain of one side',
     '(fun (x : Nat) => Nat.zero) = (fun (x : [same Nat | Bool]) => Nat.zero) : Nat -> Nat'),
    ('the domain of the type',
     '(fun (x : Nat) => Nat.zero) = (fun (x : same Nat) => Nat.zero) : [same (same Nat) | Bool] -> Nat'),
    ('the domain of both sides',
     '(fun (x : [same Nat | Bool]) => Nat.zero) = (fun (x : [same Nat | Bool]) => Nat.zero) : Nat -> Nat'),
    ('what the functions give', '(fun (x : Nat) => x) = (fun (x : same Nat) => [itself x | Nat.zero]) : Nat -> Nat'),
    ('a type that they do not have',
     '(fun (x : Nat) => [Nat.zero | Bool.true]) = (fun (x : same Nat) => [Nat.zero | Bool.true]) : Nat -> Nat'),
    ('two proofs, two numbers', """(fun (x : [True | Nat]) (y : [True | Nat]) => x) =
       (fun (x : [True | Nat]) (y : [True | Nat]) => y) : [True | Nat] -> [True | Nat] -> [True | Nat]"""),
    ('a structure without fields, a type with two elements', """(fun (x : [Unit | Bool]) (y : [Unit | Bool]) => x) =
       (fun (x : [Unit | Bool]) (y : [Unit | Bool]) => y) : [Unit | Bool] -> [Unit | Bool] -> [Unit | Bool]"""),
    ('a type that depends on the argument',
     '(fun (b : Bool) => element b) = (fun (b : same Bool) => element b) : (b : Bool) -> Family [b | Bool.true]'),
    ('a domain that depends on the argument before', """(fun (b : Bool) (x : Family b) => x) =
       (fun (b : same Bool) (x : [same (Family b) | Family Bool.false]) => x) :
       (b : Bool) -> Family b -> Family b"""),
    ('a function that is not written out', '(fun (x : same Nat) => itself [x | Nat.zero]) = itself : Nat -> Nat'),
    ('a remainder that the variable does not matter for, one that it does',
     '(fun (x : Nat) => mod (pow x [n0 | n2]) n5) = (fun (x : Nat) => n1) : Nat -> Nat'),
]


class Constants(dict):
    """The constants of the library and the numbers n0, n1, ..."""
    def __init__(self, constants, nat):
        super().__init__(constants)
        self.nat = nat

    def __contains__(self, name):
        return super().__contains__(name) or re.fullmatch(r'n\d+', name)

    def __missing__(self, name):
        return lambda given: ('lean:lit', ('Number', self.nat, digits_of(int(name[1:]))))


class Asker:
    def __init__(self):
        sources = [source for _, source, *_ in RIGHT + SECOND + WRONG] + [row[3] for row in MISLED]
        self.library = Library('\n\n'.join([LIBRARY.strip(), *sources]))
        self.names = {c.split('_')[0]: c for c, _ in self.library.items}
        self.number = ('Declared', self.names['Nat'])
        self.library.constants = Constants(self.library.constants, self.number)
        self.numerals = [self.library.constants[f'Nat.{c}']([]) for c in ('zero', 'succ')]
        self.truth = [self.library.constants[c]([]) for c in ('Bool', 'Bool.true', 'Bool.false')]
        self.heights = {}

    def operation(self, name):
        if name in DIGITS:
            return '("Digitwise" ' + ' '.join(f'("{d}")' for d in DIGITS[name].split()) + ')'
        parts = [text(t) for t in self.truth] if name in ('Equal', 'AtMost') else []
        return '(' + ' '.join([f'"{name}"', *parts]) + ')'

    def numeral(self, n):
        if isinstance(n, bool):
            return self.truth[1 if n else 2]
        t = self.numerals[0]
        for _ in range(n):
            t = app(self.numerals[1], t)
        return t

    def height(self, c, scheme):
        """One more than the highest definition in it, as Lean counts"""
        if c not in self.heights:
            below = [self.height(d, s) for d, s in self.library.items if d != c and d in free(scheme[-1])]
            self.heights[c] = max(below, default=0) + 1 if scheme[0] == 'Says' else 0
        return self.heights[c]

    def hints(self, items, functions):
        """What a reader of the file says about the functions among the declarations"""
        nat, declared = text(self.number), {c for c, _ in items}
        for operation, name in functions:
            c, o = self.names[name], self.operation(operation)
            if c not in declared:
                continue
            yield f'(suggested {c} {nat} {o})'
            yield f'(serves {nat} {o} {c})'
            truth = ' '.join(map(text, self.truth))
            if operation == 'AtMost':
                yield f'(compares {nat} {c} {truth})'
            if operation == 'Equal':
                yield f'(equates {nat} {c} {truth})'
            if name + 'Go' in self.names:
                yield f'(loops ("Const" ("Declared" {c})) {self.names[name + "Go"]})'
        if self.names['choose'] in declared:
            yield f'(chooses {nat} {self.names["choose"]})'

    def premise(self, items, hints, judgment):
        """The judgment below the declarations and the hints"""
        said = [f'(issued {c} {text(scheme)})' for c, scheme in items] + list(hints)
        said += [f'(height {c} {text(digits_of(self.height(c, scheme)))})'
                 for c, scheme in items if scheme[0] == 'Says']
        out = judgment
        for fact in reversed(said):
            out = f'(with {fact} {out})'
        for c, _ in reversed(items):
            out = f'(fresh ({c} "Name") {out})'
        return re.sub('|'.join(sorted((c for c, _ in items), key=len, reverse=True)), lambda c: '$' + c[0], out)

    def with_all(self, names):
        """The declarations of these names and what they need, in order"""
        wanted = {self.names[n] for n in names}
        found = []
        for c, scheme in reversed(self.library.items):
            if c in wanted:
                found.append((c, scheme))
                wanted |= free(scheme)
        return found[::-1]


def digits_of(n):
    out = ('Zero',)
    for digit in f'{n:b}' if n else '':
        out = ('Odd' if digit == '1' else 'Even', out)
    return out


def questions():
    """(what, whether it must be answered, the premise that asks it)"""
    ask = Asker()

    def names(source):
        return [part.split()[0] for part in re.split(r'\n\s*\n', source)]

    helpers = [(o, names(source)[-1]) for o, source in RIGHT[:9]]
    basis = [*(name for _, name in helpers), 'choose']

    def computes(operation, source, more=(), first=False):
        """`more` are further functions with the operations that hints give them, before the others or behind them"""
        f = names(source)[-1]
        items = ask.with_all([*basis, *(name for _, name in more), *names(source)])
        functions = [*more, *helpers] if first else [*helpers, *more]
        f = f'("Const" ("Declared" {ask.names[f]}))'
        return ask.premise(items, ask.hints(items, dict.fromkeys([*functions, (operation, names(source)[-1])])),
                           f'(computes {text(ask.number)} {ask.operation(operation)} {f})')

    def has_value(source, numbers, value):
        f = ('Const', ('Declared', ask.names[names(source)[-1]]))
        T = ask.truth[0] if isinstance(value, bool) else ('Const', ('Member', ask.number, place(0)))
        given = app(f, *map(ask.numeral, numbers))
        return ask.premise(ask.with_all(names(source)), [],
                           f'(equal {text(given)} {text(ask.numeral(value))} {text(T)})')

    for operation, source in RIGHT:
        if operation:
            yield f'{operation}, {names(source)[-1]}', True, computes(operation, source)
    second = [(operation, names(source)[-1]) for operation, source in SECOND[:2]]
    for operation, source in SECOND:
        for order in ('first', 'last'):
            yield (f'{operation}, {names(source)[-1]}, with the hints for its own test {order}', True,
                   computes(operation, source, second, order == 'first'))
    for operation, source, what, numbers, value in WRONG:
        if value == OPERATIONS[operation](*numbers):
            raise RuntimeError(f'{operation}, {what}: this is the right value at {numbers}')
        yield f'{operation}, {what}: its value', True, has_value(source, numbers, value)
        yield f'{operation}, {what}', False, computes(operation, source)
    for operation, meant, other, source, what, numbers, value in MISLED:
        if value == OPERATIONS[operation](*numbers):
            raise RuntimeError(f'{operation}, {what}: this is the right value at {numbers}')
        yield f'{operation}, {what}: its value', True, has_value(source, numbers, value)
        for order in ('first', 'last'):
            yield (f'{operation}, {what}, with that hint {order}', False,
                   computes(operation, source, [(meant, other)], order == 'first'))
    functions = [(operation, names(source)[-1]) for operation, source in RIGHT if operation]
    numbers = [('Numbers', f'{source} : {"Bool" if "Bool" in source else "Nat"}') for source in NUMBERS]
    for what, source in numbers + [(f'Equation, {what}', source) for what, source in EQUATIONS]:
        for right, equation in zip((True, False), variants(source)):
            c, claim = ask.library.read('claim : ' + equation)
            used = [f for _, f in functions if ask.names[f] in free(claim)]
            items = ask.with_all([*(basis if used else []), *used, *(d.split('_')[0] for d in free(claim))])
            yield (f'{what}: {equation}', right,
                   ask.premise(items, ask.hints(items, functions), f'(equal {" ".join(map(text, claim[1:]))})'))


def levels(count, seed):
    """(label, right, premise) for random pairs of levels: equal if they have the same value for all parameters"""
    chance, names = random.Random(seed), 'uvw'

    def level(depth):
        k = chance.random()
        if depth == 0 or k < .2:
            return chance.choice([('zero',), *((x,) for x in 'uvwuv')])
        if k < .45:
            return 'succ', level(depth - 1)
        return chance.choice(['max', 'imax']), level(depth - 1), level(depth - 1)

    def close(l):
        """An equal level, or one that looks like it"""
        k = chance.randrange(9)
        if k == 0:
            return 'max', l, l
        if k == 1:
            return 'max', ('zero',), l
        if k == 2:
            return 'imax', ('succ', ('zero',)), l
        if k in (3, 4) and len(l) == 3:
            return (l[0], close(l[1]), l[2]) if k == 3 else (l[0], l[1], close(l[2]))
        if k == 5 and l[0] == 'max':
            return 'max', l[2], l[1]
        if k == 6 and l[0] == 'succ':
            return 'succ', close(l[1])
        if k == 7 and l[0] == 'imax':
            return 'max', l[2], ('imax', l[1], l[2])
        if k == 8 and l[0] == 'imax' and l[2][0] == 'max':
            return 'max', ('imax', l[1], l[2][1]), ('imax', l[1], l[2][2])
        return 'max', l, ('zero',)

    def value(l, at):
        if len(l) == 1:
            return at.get(l[0], 0)
        if l[0] == 'succ':
            return value(l[1], at) + 1
        x, y = value(l[1], at), value(l[2], at)
        return 0 if l[0] == 'imax' and y == 0 else max(x, y)

    def spelled(l):
        return f'${l[0]}' if l[0] in names else '(' + ' '.join([f'"lean:{l[0]}"', *map(spelled, l[1:])]) + ')'

    points = [dict(zip(names, at)) for at in itertools.product(range(6), repeat=len(names))]
    made = 0
    while made < count:
        left = level(chance.randrange(1, 4))
        right = left
        for _ in range(chance.randrange(1, 4)):
            right = close(right)
        if chance.random() < .5:
            right = level(chance.randrange(1, 4))
        if left == right:
            continue
        premise = f'(levels {spelled(left)} {spelled(right)})'
        for x in names:
            premise = f'(fresh (${x} "Level") (with (parameter ${x}) {premise}))'
        yield f'levels {made}', all(value(left, at) == value(right, at) for at in points), premise
        made += 1


HINTS = ('parameter', 'height', 'suggested', 'serves', 'compares', 'equates', 'chooses', 'loops', 'sample', 'witness')


def ask(binary, page, directory, premises):
    """The verdict on each premise"""
    program = directory / 'questions.tcalc'
    assumed = ''.join(f'(family {f} {f})\n' for f in HINTS if f'(family {f} {f})' not in page)
    program.write_text('\n'.join(['(budget 3000000)', page, assumed + '(mode question (in $n) (out))',
                                  *(f'(infer Goal{n} {p} --- (question {n}))' for n, p in enumerate(premises)),
                                  *(f'(query question {n})' for n in range(len(premises)))]) + '\n', encoding='utf-8')
    result = subprocess.run([binary, '--lang', 'tcalc', program], text=True, capture_output=True)
    verdicts = re.findall(r'^\(queried question (\w+)\)$', result.stdout, re.M)
    if len(verdicts) != len(premises):
        raise RuntimeError(f'{len(premises)} questions, {len(verdicts)} verdicts: '
                           f'{result.stdout[-400:]} {result.stderr[-400:]}')
    return verdicts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    page_programs.add_arguments(parser)
    parser.add_argument('--only', default='', help='questions whose label contains this')
    parser.add_argument('--levels', type=int, default=60, help='how many pairs of random universe levels')
    parser.add_argument('--seed', type=int, default=1)
    args = parser.parse_args()
    sys.setrecursionlimit(20000)
    asked = [q for q in [*questions(), *levels(args.levels, args.seed)] if args.only in q[0]]
    with tempfile.TemporaryDirectory() as work:
        directory, binary = Path(work), args.binary.resolve()
        page = page_programs.program(parser, args, 'LeanComputation.module', directory)
        verdicts = ask(binary, page, directory, [premise for _, _, premise in asked])
    failed = [f'{label}: {verdict}' for (label, right, _), verdict in zip(asked, verdicts)
              if verdict != 'answered' and right or verdict not in ('undecided', 'refused') and not right]
    print(f'{len(asked) - len(failed)} passed, {len(failed)} failed')
    if failed:
        raise SystemExit('\n'.join(failed))


if __name__ == '__main__':
    main()
