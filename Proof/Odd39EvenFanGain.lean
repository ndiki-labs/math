module
public meta import Lean.PrivateName
import all Odd39FanSwitch
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd39EvenFanGain

open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd39FanPathLift Odd39FanSwitch
open scoped Classical
set_option autoImplicit false
universe u

macro "evenFanBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (evenB : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) b.val.val)
    (evenC : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) c.val.val)
    (v1 : contacts Q (Q.vertex 1)≤4) (v3 : contacts Q (Q.vertex 3)≤4)
    (cB : contacts Q b.val.val≤4) (cC : contacts Q c.val.val≤4)
    (no1B : ¬G.Adj (Q.vertex 1) b.val.val) (no1C : ¬G.Adj (Q.vertex 1) c.val.val)
    (no3B : ¬G.Adj (Q.vertex 3) b.val.val) (no3C : ¬G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let ext (i : Fin 2) : Exterior P Q apart := if i=0 then b else c
  have extCases (i : Fin 2) : i=0 ∨ i=1 := by omega
  have once : Function.Injective ext := by
    intro x y eq
    rcases extCases x with rfl|rfl <;> rcases extCases y with rfl|rfl <;>
      simp_all [ext,different,different.symm]
  let mark (k : Fin 7) : Fin 9 := ([1,0,7,2,3,4,8] : List (Fin 9))[k.val]?.getD 0
  have mark_inj : Function.Injective mark := by decide +kernel
  have step (k : Fin 6) : G.Adj (label ext (mark k.castSucc)) (label ext (mark k.succ)) := by
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Q.step 0).symm
    · exact evenB 0 (by decide)
    · exact (evenB 2 (by decide)).symm
    · exact Q.step 2
    · exact Q.step 3
    exact evenC 4 (by decide)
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
  let select (i : Fin 4) : Fin 7 := ([0,4,2,6] : List (Fin 7))[i.val]?.getD 0
  have unique : Function.Injective select := by decide +kernel
  let B (i : Fin 4) : Outside P := ⟨carrier.vertex (select i),fun k=>labelsApart k (mark (select i))⟩
  have budgetP : fourSum (fun i=>contacts P (B i).val)≤p+7 := by
    exact (evenFanBudget% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P carrier
      (fun k j=>labelsApart k (mark j)) standard (fun i=>(B i).val) select unique (fun _=>rfl)
  have slots (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have entries (i : Fin 4) : (B i).val=row Q b.val.val c.val.val i := by
    rcases slots i with rfl|rfl|rfl|rfl <;> rfl
  have budgetQ : fourSum (fun i=>contacts Q (B i).val)≤16 := by
    change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val≤16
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
  have first : G.Adj (row Q b.val.val c.val.val a) w.val.val := by
    rw [←entries]
    exact left
  have last : G.Adj (row Q b.val.val c.val.val d) w.val.val := by
    rw [←entries]
    exact right
  have onlyB (i : Fin 4) (hit : G.Adj (row Q b.val.val c.val.val i) b.val.val) : i=3 := by
    rcases slots i with rfl|rfl|rfl|rfl
    · exact (no1B hit).elim
    · exact (no3B hit).elim
    · exact (G.irrefl hit).elim
    rfl
  have onlyC (i : Fin 4) (hit : G.Adj (row Q b.val.val c.val.val i) c.val.val) : i=2 := by
    rcases slots i with rfl|rfl|rfl|rfl
    · exact (no1C hit).elim
    · exact (no3C hit).elim
    · rfl
    exact (G.irrefl hit).elim
  have bw : b≠w := by
    intro eq
    subst w
    exact ordered.ne (congrArg (fun i : Fin 4=>i.val) ((onlyB a first).trans (onlyB d last).symm))
  have cw : c≠w := by
    intro eq
    subst w
    exact ordered.ne (congrArg (fun i : Fin 4=>i.val) ((onlyC a first).trans (onlyC d last).symm))
  exact detour (Odd39FanSwitch.double G P Q apart b c w different bw cw evenB evenC a d ordered first last)

#print axioms exclude
end Erdos556External.Odd39EvenFanGain
