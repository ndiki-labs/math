module
public meta import Lean.PrivateName
import all Odd36SixLowSpecialOrders
import all Odd36SixLowOrdinary
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd36SixLowSpecial

open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd39FanPathLift Odd36SixLowSpecialOrders
open scoped Classical
set_option autoImplicit false
universe u

macro "lowSpecialCarrierBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "lowPrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

macro "lowSpecialExtra%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd37DoubleFourRoutes name.getId))

private theorem exclude_core {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c) (u v : Bool)
    (b0 : G.Adj (Q.vertex 0) b.val.val) (b2 : G.Adj (Q.vertex 2) b.val.val)
    (bExtra : G.Adj (Q.vertex (third u)) b.val.val)
    (c0 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 2) c.val.val)
    (cExtra : G.Adj (Q.vertex (third v)) c.val.val)
    (cB : contacts Q b.val.val≤3) (cC : contacts Q c.val.val≤3)
    (b1 : ¬G.Adj (Q.vertex 1) b.val.val) (b3 : ¬G.Adj (Q.vertex 3) b.val.val)
    (c1 : ¬G.Adj (Q.vertex 1) c.val.val) (c3 : ¬G.Adj (Q.vertex 3) c.val.val)
    (odd : ∀ x : Fin 7,x.val%2=0 → G.Adj (Q.vertex 1) (Q.vertex x))
    (even : ∀ x : Fin 7,x≠2 → G.Adj (Q.vertex 2) (Q.vertex x))
    (no13 : ¬G.Adj (Q.vertex 1) (Q.vertex 3)) (no15 : ¬G.Adj (Q.vertex 1) (Q.vertex 5)) :
    False := by
  classical
  let ext (i : Fin 2) : Exterior P Q apart := if i=0 then b else c
  have extCases (i : Fin 2) : i=0 ∨ i=1 := by omega
  have once : Function.Injective ext := by
    intro x y eq
    rcases extCases x with rfl|rfl <;> rcases extCases y with rfl|rfl <;>
      simp_all [ext,different,different.symm]
  by_cases chord : G.Adj (Q.vertex 3) (Q.vertex 5)
  · have directInjective : Function.Injective (direct u) := by cases u <;> decide
    apply detour (lift ext once (d:=1) (direct u) directInjective (by decide) (by decide)
      (by cases u <;> decide) (by cases u <;> decide) ?_)
    intro k
    cases u <;> fin_cases k <;>
      first | exact Q.step 0 | exact Q.step 1 | exact b2 | exact bExtra.symm |
        exact (Q.step 3).symm | exact chord | exact Q.step 5 |
        exact odd 4 (by decide) | exact (even 5 (by decide)).symm
  have v1 := (lowPrior% Erdos556External.Odd39SixDetour.three_missing)
    G Q 1 3 5 (by decide) (by decide) (by decide) no13 no15
  have v3 := (lowPrior% Erdos556External.Odd39SixDetour.three_missing)
    G Q 3 1 5 (by decide) (by decide) (by decide) (fun hit=>no13 hit.symm) chord
  let mark (k : Fin 7) : Fin 9 :=
    ([1,if v then 6 else 4,8,0,7,2,3] : List (Fin 9))[k.val]?.getD 0
  have mark_inj : Function.Injective mark := by cases v <;> decide
  have step (k : Fin 6) : G.Adj (label ext (mark k.castSucc)) (label ext (mark k.succ)) := by
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · cases v
      · exact odd 4 (by decide)
      exact odd 6 (by decide)
    · cases v
      · exact cExtra
      exact cExtra
    · exact c0.symm
    · exact b0
    · exact b2.symm
    exact Q.step 2
  have labelsApart (i : Fin (p+1)) (j : Fin 9) : P.vertex i≠label ext j := by
    refine Fin.addCases (m:=7) (n:=2) ?_ ?_ j
    · intro a
      change P.vertex i≠Fin.append Q.vertex (fun t=>(ext t).val.val) (Fin.castAdd 2 a)
      rw [Fin.append_left]
      exact apart i a
    intro a
    rw [extra_label]
    exact (ext a).val.property i
  let carrier : Path G.Adj 7 := ⟨label ext∘mark,(label_inj ext once).comp mark_inj,step⟩
  let select (i : Fin 4) : Fin 7 := ([0,6,4,2] : List (Fin 7))[i.val]?.getD 0
  have unique : Function.Injective select := by decide +kernel
  let B (i : Fin 4) : Outside P := ⟨carrier.vertex (select i),fun k=>labelsApart k (mark (select i))⟩
  have budgetP : fourSum (fun i=>contacts P (B i).val)≤p+7 := by
    exact (evenFanBudget% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P carrier
      (fun k j=>labelsApart k (mark j)) standard (fun i=>(B i).val) select unique (fun _=>rfl)
  have slots (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have budgetQ : fourSum (fun i=>contacts Q (B i).val)≤14 := by
    change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val≤14
    omega
  let Z := Exterior P Q apart
  let rowB (i : Fin 4) (z : Z) := G.Adj (B i).val z.val.val
  have A := four_split G minimum P Q apart B
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have many : Fintype.card Z<Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
      Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
    unfold fourSum at A
    dsimp only at A
    rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
      exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at A
    change 4*δ≤fourSum (fun i=>contacts P (B i).val)+fourSum (fun i=>contacts Q (B i).val)+
      (Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at A
    omega
  obtain ⟨a,d,ordered,w,left,right⟩ := one_common_neighbour rowB many
  have hasB (i : Fin 4) (edge : rowB i b) : i=3 := by
    rcases slots i with rfl|rfl|rfl|rfl
    · exact (b1 edge).elim
    · exact (b3 edge).elim
    · exact (G.irrefl edge).elim
    rfl
  have hasC (i : Fin 4) (edge : rowB i c) : i=2 := by
    rcases slots i with rfl|rfl|rfl|rfl
    · exact (c1 edge).elim
    · exact (c3 edge).elim
    · rfl
    exact (G.irrefl edge).elim
  have bw : b≠w := by
    intro eq
    subst w
    have same := (hasB a left).trans (hasB d right).symm
    subst d
    omega
  have cw : c≠w := by
    intro eq
    subst w
    have same := (hasC a left).trans (hasC d right).symm
    subst d
    omega
  let X := Odd37DoubleFourRoutes.extra b c w
  have entries (i : Fin 4) : (B i).val=label X (rows i) := by
    rcases slots i with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨f,inj,first,last,steps⟩ := Odd36SixLowSpecialOrders.route u v a d ordered
  have edge (x y : Fin 10) (r : forward u v a d x y) : G.Adj (label X x) (label X y) := by
    rcases r with ⟨lo,n,hi⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl|rfl⟩|
      ⟨hit,rfl⟩|⟨hit,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact consecutive X (by omega) n
    · exact odd 4 (by decide)
    · exact odd 6 (by decide)
    · exact even 0 (by decide)
    · exact even 4 (by decide)
    · exact even 5 (by decide)
    · exact even 6 (by decide)
    · rcases hit with rfl|rfl|same
      · exact b0
      · exact b2
      have lo : x.val<7 := by have cap := (third u).isLt;omega
      rw [core_label X x lo]
      exact (show (⟨x.val,lo⟩ : Fin 7)=third u from Fin.ext same).symm ▸ bExtra
    · rcases hit with rfl|rfl|same
      · exact c0
      · exact c2
      have lo : x.val<7 := by have cap := (third v).isLt;omega
      rw [core_label X x lo]
      exact (show (⟨x.val,lo⟩ : Fin 7)=third v from Fin.ext same).symm ▸ cExtra
    · exact entries a ▸ left
    exact entries d ▸ right
  apply detour (lift X
    ((lowSpecialExtra% Erdos556External.Odd37DoubleFourRoutes.extra_inj) b c w different bw cw)
    (d:=1) f inj (by decide) (by decide) first last ?_)
  intro k
  exact (steps k).elim (edge _ _) (fun h=>(edge _ _ h).symm)

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c) (u v : Bool)
    (profile : Odd36SixLowOrdinary.Missing G Q={6,8})
    (b0 : G.Adj (Q.vertex 0) b.val.val) (b2 : G.Adj (Q.vertex 2) b.val.val)
    (bExtra : G.Adj (Q.vertex (third u)) b.val.val)
    (c0 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 2) c.val.val)
    (cExtra : G.Adj (Q.vertex (third v)) c.val.val)
    (cB : contacts Q b.val.val≤3) (cC : contacts Q c.val.val≤3) : False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have noNear (w : Exterior P Q apart) (x y : Fin 7) (next : x.val+1=y.val)
      (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) : False :=
    noLift (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T w.val w.property x y next hitX.symm hitY.symm)
  have available (e : Fin 16) (hinge : Odd36SixLowOrdinary.hinges.contains e=true)
      (free : e∉({6,8}:Finset (Fin 16))) {x y : Fin 7} (ne : x≠y)
      (eq : Odd39TripleFanOrders.edge e=s(x,y)) : G.Adj (Q.vertex x) (Q.vertex y) := by
    apply Odd37SixDetourMissing.physical G Q ?_ ne eq
    intro missing
    have part : e∈Odd36SixLowOrdinary.Missing G Q := Finset.mem_filter.mpr ⟨missing,hinge⟩
    exact free (profile ▸ part)
  have no13 : ¬G.Adj (Q.vertex 1) (Q.vertex 3) := by
    have mem : (6 : Fin 16)∈Odd36SixLowOrdinary.Missing G Q := by rw [profile];decide
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.2
  have no15 : ¬G.Adj (Q.vertex 1) (Q.vertex 5) := by
    have mem : (8 : Fin 16)∈Odd36SixLowOrdinary.Missing G Q := by rw [profile];decide
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.2
  have odd (x : Fin 7) (even : x.val%2=0) : G.Adj (Q.vertex 1) (Q.vertex x) := by
    have cases : x=0 ∨ x=2 ∨ x=4 ∨ x=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact (Q.step 0).symm
    · exact Q.step 1
    · exact available 7 (by decide) (by decide) (by decide) (by decide)
    exact available 9 (by decide) (by decide) (by decide) (by decide)
  have even (x : Fin 7) (ne : x≠2) : G.Adj (Q.vertex 2) (Q.vertex x) := by
    have cases : x=0 ∨ x=1 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact available 1 (by decide) (by decide) (by decide) (by decide)
    · exact (Q.step 1).symm
    · exact Q.step 2
    · exact available 10 (by decide) (by decide) (by decide) (by decide)
    · exact available 11 (by decide) (by decide) (by decide) (by decide)
    exact available 12 (by decide) (by decide) (by decide) (by decide)
  exact exclude_core G minimum margin P Q apart standard detour b c different u v
    b0 b2 bExtra c0 c2 cExtra cB cC
    (noNear b 0 1 rfl b0) (noNear b 2 3 rfl b2)
    (noNear c 0 1 rfl c0) (noNear c 2 3 rfl c2) odd even no13 no15

#print axioms exclude
end Erdos556External.Odd36SixLowSpecial
