module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all OddWindowChord
import all Odd34CliqueContactBudget
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Three-edge detours at surplus 17. -/
namespace Erdos556External.Odd34ThreeDetour12

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd70ThreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ) (long : 10≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 3
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    let h := 0
    have room : h+3≤q := by decide
    let A := firstRows T h room
    let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
    let E := T.window (D:=3) ⟨0,by decide⟩
    have pBound : fourSum (fun r=>contacts P (A r).val)≤p+4 := by
      exact (odd70ThreeFact% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) noStandard (fun r=>(A r).val) id (fun _ _ e=>e) (fun _=>rfl)
    have each (r : Fin 4) : contacts Q (A r).val≤3 :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q ⟨h+r.val,by have := r.isLt;omega⟩
    have qBound : fourSum (fun r=>contacts Q (A r).val)≤12 := by
      have e₀ := each 0
      have e₁ := each 1
      have e₂ := each 2
      have e₃ := each 3
      unfold fourSum
      dsimp only
      omega
    have counted := four_split G minimum P Q apart A
    have order := split_order G P Q apart
    have double : Nonempty (FourRowNonconsecutive.Witnesses row 2) := by
      by_contra absence
      have externalCap : Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}≤Fintype.card Z+2 := by
        by_contra! greater
        exact absence (Odd36CrossCharge.recruit G P Q apart noDetour h room (by
          change Fintype.card Z+2 <
            Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
            Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}
          omega))
      have allRows : fourSum (fun r=>contacts Q (A r).val)≥11 := by
        unfold fourSum at counted pBound qBound ⊢
        dsimp only at counted pBound qBound ⊢
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        change 4*δ≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
        change Fintype.card V=p+3+2+Fintype.card Z at order
        omega
      have index (i : Fin 4) : (A i).val=Q.vertex i :=
        congrArg Q.vertex (Fin.ext (Nat.zero_add _))
      have cap (i : Fin 4) : contacts Q (Q.vertex i)≤3 := by rw [←index];exact each i
      have hole (i j : Fin 4) (ne : j≠i) (closed : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
          contacts Q (Q.vertex i)≤2 := by
        let S := (Finset.univ : Finset (Fin 4)).filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
        have sub : S⊆((Finset.univ.erase i).erase j) := by
          intro k hk
          have link := (Finset.mem_filter.mp hk).2
          exact Finset.mem_erase.mpr ⟨fun eq=>closed (eq ▸ link),
            Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ link),Finset.mem_univ _⟩⟩
        have bound := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at bound
        have same : contacts Q (Q.vertex i)=S.card :=
          (fanFact% Erdos556External.TwoPathExtension.filter_card) _
        omega
      have clique (i j : Fin 4) (ne : i≠j) : G.Adj (Q.vertex i) (Q.vertex j) := by
        by_contra! closed
        have one := hole i j ne.symm closed
        have two := hole j i ne (fun link=>closed link.symm)
        have cap0 := cap 0
        have cap1 := cap 1
        have cap2 := cap 2
        have cap3 := cap 3
        unfold fourSum at allRows
        dsimp only at allRows
        rw [index,index,index,index] at allRows
        have options (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
        rcases options i with rfl|rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl|rfl <;>
          first | exfalso; exact ne rfl | omega
      have shorterBudget : fourSum (fun r=>contacts P (A r).val)≤p+3 := by
        have improved := Odd34CliqueContactBudget.bound G P Q.vertex apart clique noStandard (by omega)
        simpa only [index] using improved
      have many : Fintype.card Z+2≤Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
        unfold fourSum at counted shorterBudget qBound
        dsimp only at counted shorterBudget qBound
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        change 4*δ≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
        change Fintype.card V=p+3+2+Fintype.card Z at order
        omega
      let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
      have hit {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
      have nil (r s : Fin 4) (closed : ∀ z,¬(row r z ∧ row s z)) : (S r∩S s).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z mem
        obtain ⟨lr,ls⟩ := Finset.mem_inter.mp mem
        exact closed z ⟨hit lr,hit ls⟩
      have c01 := nil 0 1 (consecutive_disjoint G P Q apart noDetour h room 0 1 (by decide))
      have c12 := nil 1 2 (consecutive_disjoint G P Q apart noDetour h room 1 2 (by decide))
      have c23 := nil 2 3 (consecutive_disjoint G P Q apart noDetour h room 2 3 (by decide))
      have c02 : (S 0∩S 2).card=0 := nil 0 2 (fun z ⟨first,last⟩=>noLift
        (OddWindowChord.extend_right symmetric T (i:=0) (j:=2) (by decide) (by decide)
          z.val z.property first last.symm (clique 1 3 (by decide))))
      have c13 : (S 1∩S 3).card=0 := nil 1 3 (fun z ⟨first,last⟩=>noLift
        (OddWindowChord.extend_left symmetric T (i:=1) (j:=3) (by decide) (by decide) (by decide)
          z.val z.property first last.symm (clique 0 2 (by decide))))
      have c03 : (S 0∩S 3).card≤1 := by
        by_contra! larger
        let U := {z : Z // z∈S 0∩S 3}
        have eq : Fintype.card U=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
        obtain ⟨select⟩ : Nonempty (Fin 2 ↪ U) :=
          Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,eq] using (show 2≤(S 0∩S 3).card by omega))
        exact absence ⟨⟨0,3,by decide,fun i=>(select i).val,fun _ _ eq=>select.injective (Subtype.ext eq),
          fun i=>hit (Finset.mem_inter.mp (select i).property).1,
          fun i=>hit (Finset.mem_inter.mp (select i).property).2⟩⟩
      have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (fanFact% Erdos556External.TwoPathExtension.filter_card) _
      rw [countAt 0,countAt 1,countAt 2,countAt 3] at many
      omega
    obtain ⟨fan⟩ := double
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd70ThreeFact% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+1 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+1
      have fixedQ : q=3 := rfl
      omega
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    dsimp only [q] at budgetB qBoundB order lastCount
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd34ThreeDetour12
