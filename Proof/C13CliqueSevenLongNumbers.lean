module
import all C13CliqueSevenRemainder
import all C13CliqueSevenBipartiteSixPath
import all C13CliqueSevenNonBipartite

/-! Christian Hissibini, private. The finite coverage lemma for the
actual shortest-return ledger. Its state consists of cardinalities and
edge debts. No graph or coloring is enumerated. -/
namespace Erdos556External.C13CliqueSevenLongNumbers

open C13CliqueSevenBipartiteSixPath (badLeft badRight)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev cap := C13CliqueSevenRemainder.cap

def exceptions (j z : Nat) : Nat :=
  if j=0 then if z≤2 then z else 1 else if z=1 then 1 else 0

def bonus (j z : Nat) : Nat :=
  z + 8 - 2*j - (if 0<z then 2 else 0) + 2 - (if j=1 ∧ z≠1 then 1 else 0)

def active (u h j z : Nat) : Nat := u-h-(z-exceptions j z)

def coreTerm (l c : Nat) : Nat :=
  c+min (cap l) (cap (l-c)+c*(l-c))

def coreMax (h l a : Nat) : Nat :=
  4*h+2*a+max (cap l)
    (if 3≤h then ((List.range (a+1)).map (coreTerm l)).foldr max 0 - 9 else 0)

def inside (u h j z : Nat) : Nat :=
  let l := u-h
  let a := active u h j z
  min (cap u) (min (cap l+2*h+min (h*a) (2*h+3*a)) (coreMax h l a))

def base (b u h j z : Nat) : Nat :=
  28+(b-7)+(if j=2 then 2 else 6)+2*u+4*(h+j)+bonus j z

def critical (b u h j z : Nat) : Prop :=
  C13OddRimBudget.manuscriptFloor b ≤ base b u h j z + inside u h j z + min (h+j) 5

instance (b u h j z : Nat) : Decidable (critical b u h j z) := by
  unfold critical
  infer_instance

private theorem le_fold {x : Nat} {L : List Nat} (hx : x∈L) :
    x≤L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons y tail ih =>
    rcases List.mem_cons.mp hx with rfl|rest
    · exact le_max_left _ _
    exact (ih rest).trans (le_max_right _ _)

theorem core_pays {h l a c t e lEdges : Nat} (room : c≤a)
    (headcount : 3*t≤h) (lightcount : 3*t≤c) (empty : t=0→c=0)
    (bank : e+9*t≤4*h+2*a+c) (stock : lEdges≤cap l)
    (stability : lEdges≤cap (l-c)+c*(l-c)) :
    e+lEdges≤coreMax h l a := by
  unfold coreMax
  by_cases zero : t=0
  · have step := le_max_left (cap l)
        (if 3≤h then ((List.range (a+1)).map (coreTerm l)).foldr max 0-9 else 0)
    have cz := empty zero
    omega
  have atLeast : 3≤h := by omega
  rw [if_pos atLeast]
  let S := (List.range (a+1)).map (coreTerm l)
  change e+lEdges≤4*h+2*a+max (cap l) (S.foldr max 0-9)
  have bound : coreTerm l c≤S.foldr max 0 := le_fold
    (List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩)
  have minCap := le_min stock stability
  have maxCap := le_max_right (cap l) (S.foldr max 0-9)
  change c+min (cap l) (cap (l-c)+c*(l-c))≤S.foldr max 0 at bound
  omega

private def covers (b : Nat) : Bool :=
  (List.range (b-18)).all fun u=>
    (List.range (u+1)).all fun h=>
      (List.range 3).all fun j=>
        (List.range (if j=2 then 1 else u-h+1)).all fun z=>
          (decide (¬critical b u h j z ∨ (b=49 ∧ u=30 ∧ h≤7))) &&
          ((List.range (h+1)).all fun g=> decide (6≤g+j →
            base b u h j z + min (inside u h j z) (u-g+cap (u-g)) + g+j
              < C13OddRimBudget.manuscriptFloor b))

private theorem coverage : ∀ b : Fin 50,38≤b.val → covers b.val=true := by decide +kernel

theorem ordinary {b u h j z : Nat} (lo : 38≤b) (hi : b≤49) (out : u<b-18)
    (marked : h≤u) (ends : j≤2) (near : z≤u-h) (both : j=2→z=0) :
    ¬critical b u h j z ∨ (b=49 ∧ u=30 ∧ h≤7) := by
  have test := coverage ⟨b,by omega⟩ lo
  unfold covers at test
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at test
  have zRoom : z < (if j=2 then 1 else u-h+1) := by
    split
    · rename_i eq
      have := both eq
      omega
    omega
  have row := test u out h (by omega) j (by omega) z zRoom
  exact row.1

theorem many {b u h j z g : Nat} (lo : 38≤b) (hi : b≤49) (out : u<b-18)
    (marked : h≤u) (ends : j≤2) (near : z≤u-h) (both : j=2→z=0)
    (high : g≤h) (many : 6≤g+j) :
    base b u h j z + min (inside u h j z) (u-g+cap (u-g)) + g+j
      < C13OddRimBudget.manuscriptFloor b := by
  have test := coverage ⟨b,by omega⟩ lo
  unfold covers at test
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at test
  have zRoom : z < (if j=2 then 1 else u-h+1) := by
    split
    · rename_i eq
      have := both eq
      omega
    omega
  have row := test u out h (by omega) j (by omega) z zRoom
  exact row.2 g (by omega) many

def sideCap (a b D : Nat) : Nat :=
  let s := badLeft b D
  let t := badRight a s D
  if min a b < 3 ∨ a < s+4 ∨ b≤t+1 then a else min a (1+D/(b-t-1))

private def needed (h j z : Nat) : Nat :=
  C13OddRimBudget.manuscriptFloor 49-(base 49 30 h j z+min (h+j) 5)

private def bipChecks (h j z : Nat) : Bool :=
  (List.range 31).all fun a =>
    let b := 30-a
    (List.range (a*b+1-needed h j z)).all fun D=>
      (List.range (h+1)).all fun m=>
        decide (m≤sideCap a b D ∧ h-m≤sideCap b a D →
          ∀ q : Fin (z+1), q.val+m≤a → z-q.val+(h-m)≤b →
            ¬(q.val*(z-q.val) ≤ D+min 2 (z/2) ∧
              q.val*(h-m) ≤ D+exceptions j z*(h-m) ∧
              (z-q.val)*m ≤ D+exceptions j z*m))

private def checkedCritical (h j z : Nat) : Prop :=
  C13CliqueSevenNonBipartite.cap 30 < needed h j z ∧ bipChecks h j z=true

private instance (h j z : Nat) : Decidable (checkedCritical h j z) := by unfold checkedCritical;infer_instance

private theorem denseChecks : ∀ h : Fin 8,∀ j : Fin 3,
    ∀ z : Fin 31, z.val≤30-h.val → (j.val=2→z.val=0) →
    critical 49 30 h.val j.val z.val → checkedCritical h.val j.val z.val := by
  decide +kernel

theorem dense_nonbip {h j z e : Nat} (marked : h≤7) (ends : j≤2) (near : z≤30-h)
    (both : j=2→z=0) (tight : critical 49 30 h j z)
    (induced : e≤C13CliqueSevenNonBipartite.cap 30) :
    base 49 30 h j z+e+min (h+j) 5<C13OddRimBudget.manuscriptFloor 49 := by
  have test := denseChecks ⟨h,by omega⟩ ⟨j,by omega⟩ ⟨z,by omega⟩ near both tight
  have strict : C13CliqueSevenNonBipartite.cap 30 < needed h j z := test.1
  unfold needed at strict
  omega

theorem dense_bipartite {h j z e a b m m' q q' D : Nat} (marked : h≤7) (ends : j≤2)
    (near : z≤30-h) (both : j=2→z=0) (tight : critical 49 30 h j z)
    (shores : a+b=30) (markedShore : m+m'=h) (nearShore : q+q'=z)
    (fitA : q+m≤a) (fitB : q'+m'≤b)
    (debt : e+D=a*b) (leftCap : m≤sideCap a b D) (rightCap : m'≤sideCap b a D)
    (nearDebt : q*q'≤D+min 2 (z/2)) (leftDebt : q*m'≤D+exceptions j z*m')
    (rightDebt : q'*m≤D+exceptions j z*m) :
    base 49 30 h j z+e+min (h+j) 5<C13OddRimBudget.manuscriptFloor 49 := by
  have test := denseChecks ⟨h,by omega⟩ ⟨j,by omega⟩ ⟨z,by omega⟩ near both tight
  have hp := test.2
  unfold bipChecks at hp
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  by_contra! fail
  have threshold : needed h j z≤e := by unfold needed;omega
  have aa : a<31 := by omega
  have bb : b=30-a := by omega
  have dm : D<a*(30-a)+1-needed h j z := by rw [←bb];omega
  have mh : m'=h-m := by omega
  have qr : q'=z-q := by omega
  subst b
  subst m'
  subst q'
  exact hp a aa D dm m (by omega) ⟨leftCap,rightCap⟩ ⟨q,by omega⟩ fitA fitB
    ⟨nearDebt,leftDebt,rightDebt⟩

#print axioms ordinary
#print axioms many
end Erdos556External.C13CliqueSevenLongNumbers
