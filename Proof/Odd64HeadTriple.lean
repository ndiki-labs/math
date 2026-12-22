module
public meta import Lean.PrivateName
import all Odd64Cuts
import all Erdos556External.Odd104TripleCertificate
import all Erdos556External.Odd104TripleCut
import Lean

/-! Christian Hissibini, private. The surplus-fourteen head pays
for all three-component cuts outright. The finite check uses only the
convex-cell corners and no geometric alternative. -/
namespace Erdos556External.Odd64HeadTriple

open AdaptiveCutCaps Odd112CreditFormula DiscreteConvexCutEnds Odd104TripleCertificate
open DiscreteConvexCreditCut
open Odd64Cuts (headSurplus headSurplus_bounds)
set_option autoImplicit false

macro "c153HeadTripleFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.Odd104TripleCertificate name.getId))

private def check (m s t x y z : Nat) : Bool :=
  let lo := ordinaryLower (headSurplus m) s
  if lo≤x ∧ x<s ∧ lo≤y ∧ y<s ∧ lo≤z ∧ z<s then
    let f := AdaptiveTwoCutExecutable.cap m (headSurplus m)
    let credit := formula m t
    decide (f x+f y+f z≤f s+bestTwo (credit x) (credit y) (credit z))
  else true

private def row (m s t : Nat) : Bool :=
  let endpoints := anchors m (ordinaryLower (headSurplus m) s) (s-1)
  endpoints.all fun x => endpoints.all fun y => check m s t x y (s+2*t-x-y)

def verify (m : Nat) : Bool :=
  (List.range (Odd64Cuts.middle m-(4*m+1))).all fun i => (List.range 31).all fun t => row m (4*m+1+i) t

private theorem check_sound {m s t a b c : Nat} (room : 2*(headSurplus m-1)+1≤m)
    (checked : check m s t a b c=true)
    (ha : ordinaryLower (headSurplus m) s≤a ∧ a<s) (hb : ordinaryLower (headSurplus m) s≤b ∧ b<s)
    (hc : ordinaryLower (headSurplus m) s≤c ∧ c<s) :
    cap m (headSurplus m-1) a+cap m (headSurplus m-1) b+cap m (headSurplus m-1) c≤
      cap m (headSurplus m-1) s+bestTwo (formula m t a) (formula m t b) (formula m t c) := by
  unfold check at checked
  rw [if_pos (show ordinaryLower (headSurplus m) s≤a ∧ a<s ∧ ordinaryLower (headSurplus m) s≤b ∧ b<s ∧
    ordinaryLower (headSurplus m) s≤c ∧ c<s from ⟨ha.1,ha.2,hb.1,hb.2,hc.1,hc.2⟩)] at checked
  have bound := of_decide_eq_true checked
  simpa only [AdaptiveTwoCutExecutableSound.cap_matches (by have h:=headSurplus_bounds m;omega : 1≤headSurplus m) room] using bound

theorem groups {m s t a b c : Nat} (room : 2*(headSurplus m-1)+1≤m) (checked : verify m=true)
    (lower : 4*m+1≤s) (upper : s<Odd64Cuts.middle m) (few : t≤30)
    (aIn : ordinaryLower (headSurplus m) s≤a ∧ a<s) (bIn : ordinaryLower (headSurplus m) s≤b ∧ b<s)
    (cIn : ordinaryLower (headSurplus m) s≤c ∧ c<s) (orderA : a≤b) (orderB : b≤c)
    (sum : a+b+c=s+2*t) :
    cap m (headSurplus m-1) a+cap m (headSurplus m-1) b+cap m (headSurplus m-1) c≤cap m (headSurplus m-1) s+formula m t a+formula m t b := by
  classical
  let lo := ordinaryLower (headSurplus m) s
  let hi := s-1
  let anchor (x : Nat) : Prop := x∈anchors m lo hi
  have index : s-(4*m+1)∈List.range (Odd64Cuts.middle m-(4*m+1)) := List.mem_range.mpr (by omega)
  have rowAt := List.all_eq_true.mp (List.all_eq_true.mp checked _ index) t
    (List.mem_range.mpr (by omega : t<31))
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at rowAt
  have pieces (x : Nat) (low : lo≤x) (high : x≤hi) :
      ∃ l r,lo≤l ∧ l≤x ∧ x≤r ∧ r≤hi ∧ anchor l ∧ anchor r ∧
        Convex (cap m (headSurplus m-1)) l r ∧ ∀ w,l≤w → w≤r → formula m t w=formula m t x :=
    (c153HeadTripleFact% Erdos556External.Odd104TripleCertificate.pieces) room low high
  have chosen : cap m (headSurplus m-1) a+cap m (headSurplus m-1) b+cap m (headSurplus m-1) c≤
      cap m (headSurplus m-1) s+bestTwo (formula m t a) (formula m t b) (formula m t c) :=
    (c153HeadTripleFact% Erdos556External.Odd104TripleCertificate.endpoint_reduce) pieces pieces
      (by
        intro x y z xl xh yl yh zl zh mass loc
        have hx : lo≤x ∧ x<s := ⟨xl,by dsimp only [hi] at xh;omega⟩
        have hy : lo≤y ∧ y<s := ⟨yl,by dsimp only [hi] at yh;omega⟩
        have hz : lo≤z ∧ z<s := ⟨zl,by dsimp only [hi] at zh;omega⟩
        have lookup (i j : Nat) (atI : anchor i) (atJ : anchor j) :=
          List.all_eq_true.mp (List.all_eq_true.mp rowAt i atI) j atJ
        rcases loc with ⟨atX,atY⟩ | ⟨atX,atZ⟩ | ⟨atY,atZ⟩
        · have raw := lookup x y atX atY
          rw [show s+2*t-x-y=z by omega] at raw
          exact check_sound room raw hx hy hz
        · have raw := lookup x z atX atZ
          rw [show s+2*t-x-z=y by omega] at raw
          have h := check_sound room raw hx hz hy
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, bestTwo, Nat.max_comm,
            Nat.max_left_comm, Nat.max_assoc] using h
        have raw := lookup y z atY atZ
        rw [show s+2*t-y-z=x by omega] at raw
        have h := check_sound room raw hy hz hx
        simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, bestTwo, Nat.max_comm,
          Nat.max_left_comm, Nat.max_assoc] using h)
      ⟨aIn.1,by dsimp only [hi];omega⟩ ⟨bIn.1,by dsimp only [hi];omega⟩
      ⟨cIn.1,by dsimp only [hi];omega⟩ sum
  rw [two_smallest (m := m) (t := t) orderA orderB] at chosen
  simpa only [Nat.add_assoc] using chosen

#print axioms groups

end Erdos556External.Odd64HeadTriple
