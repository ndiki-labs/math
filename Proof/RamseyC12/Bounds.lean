module
import all RamseyC12.Minimal

namespace RamseyC12

/-- Arithmetic ceilings only; their graph-theoretic applicability is open. -/
def shortCap (n : Nat) : Nat :=
  let r := 1 + (n - 1) % 10
  (11 * n - r * (12 - r)) / 2

def missingEdges (source target : Nat) : Nat :=
  let threshold := max 6 ((target + 3) / 2)
  if 6 ≤ source ∧ threshold ≤ target then
    (source - 5) * (target - threshold + 1) else 0

def bipartiteCap (n : Nat) : Nat :=
  ((List.range (n / 2 + 1)).map fun a =>
    a * (n - a) - max (missingEdges a (n - a)) (missingEdges (n - a) a)).foldl max 0

def smallCap (n : Nat) : Nat :=
  if n < 12 then n * (n - 1) / 2
  else max (bipartiteCap n) (max (shortCap n) ((n - 1) ^ 2 / 4 + 1))

def step (n : Nat) : Nat :=
  if n ≤ 35 then (n + 1) / 3 else if n ≤ 43 then 9 else 10

/-- Exact recurrence from PREUVE.md. No bound on graphs is postulated here. -/
def ceiling : Nat → Nat
  | 0 => smallCap 0
  | n + 1 => if n + 1 ≤ 22 then smallCap (n + 1) else ceiling n + step (n + 1)

theorem ceiling22 : ceiling 22 = 111 := by decide
theorem ceiling45 : ceiling 45 = 329 := by decide

theorem ceiling_step (n : Nat) (hn : 23 ≤ n) :
    ceiling n = ceiling (n - 1) + step n := by
  cases n with
  | zero => omega
  | succ n => simp [ceiling, show ¬ n + 1 ≤ 22 by omega]

theorem ceiling_monotone_step (n : Nat) (hn : 23 ≤ n) :
    ceiling (n - 1) ≤ ceiling n := by
  rw [ceiling_step n hn]
  omega

/-- Finite numerical checks are proved by the Lean kernel's decision procedure. -/
theorem degree_table : ∀ n : Fin 46, 23 ≤ n.val →
    (n.val ≤ 35 → n.val + 2 ≤ 3 * (step n.val + 1)) ∧
    (36 ≤ n.val → 10 ≤ step n.val + 1) ∧
    (44 ≤ n.val → 11 ≤ step n.val + 1) := by decide

theorem ceiling_table : (List.range 46).map ceiling =
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 56, 58, 61, 65, 70, 76, 83, 91, 100, 110, 111, 119, 127, 135, 144, 153, 162, 172, 182, 192, 203, 214, 225, 237, 246, 255, 264, 273, 282, 291, 300, 309, 319, 329] := by decide

end RamseyC12
