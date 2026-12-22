module
import all Odd29Q3SingleBudget
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Even20ThreeCliqueSaturation
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 36≤δ)
    (P : Path G.Adj (25+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (complete : ∀ i j,i≠j → G.Adj (Q.vertex i) (Q.vertex j))
    (covered : ∀ z : Exterior P Q apart,∃ i,G.Adj z.val.val (Q.vertex i))
    (rich : 24≤fourSum (fun r=>contacts P (Q.vertex r))) : False := by
  classical
  have small := Odd29Q3SingleBudget.chords02_03_window G P Q apart standard
    (complete 0 2 (by decide)) (complete 0 3 (by decide))
  let start : Sum (Fin 5) Unit → Nat := Sum.elim (fun i=>5*i.val+(if i=0 then 0 else 1)) (fun _=>5)
  let width : Sum (Fin 5) Unit → Nat := Sum.elim (fun _=>5) (fun _=>1)
  let block := Odd29BlockPartition.block G P Q.vertex 5 1
  let quota : Sum (Fin 5) Unit → Nat := Sum.elim (fun _=>4) (fun _=>block.card)
  have covers (i : Fin 26) : ∃ g : Sum (Fin 5) Unit,start g ≤ i.val ∧ i.val < start g+width g := by
    have enum : i.val ≤ 4 ∨ i.val=5 ∨ (6 ≤ i.val ∧ i.val ≤ 10) ∨ (11 ≤ i.val ∧ i.val ≤ 15) ∨
        (16 ≤ i.val ∧ i.val ≤ 20) ∨ (21 ≤ i.val ∧ i.val ≤ 25) := by omega
    rcases enum with h|h|h|h|h|h
    · exact ⟨Sum.inl 0, by simpa [start,width] using And.intro (Nat.zero_le i.val) (show i.val < 5 by omega)⟩
    · exact ⟨Sum.inr (), by simpa [start,width] using And.intro (show 5 ≤ i.val by omega) (show i.val < 6 by omega)⟩
    · exact ⟨Sum.inl 1, by simpa [start,width] using And.intro h.1 (show i.val < 11 by omega)⟩
    · exact ⟨Sum.inl 2, by simpa [start,width] using And.intro h.1 (show i.val < 16 by omega)⟩
    · exact ⟨Sum.inl 3, by simpa [start,width] using And.intro h.1 (show i.val < 21 by omega)⟩
    exact ⟨Sum.inl 4, by simpa [start,width] using And.intro h.1 (show i.val < 26 by omega)⟩
  have quotas (g : Sum (Fin 5) Unit) : (Odd29BlockPartition.block G P Q.vertex (start g) (width g)).card≤quota g := by
    cases g with
    | inl i => exact small _
    | inr i => exact le_rfl
  have total := Odd29BlockPartition.contact_sum G P Q.vertex start width quota covers quotas
  have enum : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [quota,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Fintype.card_unique,Nat.nsmul_eq_mul,one_mul] at total
  simp only [enum,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Finset.sum_singleton,
    Fin.reduceEq,or_self,not_false_eq_true] at total
  have sat : 4≤block.card := by
    unfold fourSum at rich
    dsimp only at rich
    omega
  let row : Finset (Fin 4) := Finset.univ.filter fun i=>G.Adj (Q.vertex i) (P.vertex 5)
  have image : block⊆row.image (fun i=>(i,(5 : Fin 26))) := by
    intro v hit
    have spec := (Finset.mem_filter.mp hit).2
    have equal : v.2=5 := Fin.ext (by
      change 5≤v.2.val ∧ v.2.val<6 ∧ _ at spec
      change v.2.val=5
      omega)
    exact Finset.mem_image.mpr ⟨v.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,equal ▸ spec.2.2⟩,
      Prod.ext rfl equal.symm⟩
  have all : row=Finset.univ := by
    apply Finset.eq_univ_of_card
    have cap := (Finset.card_le_card image).trans Finset.card_image_le
    have size : row.card≤4 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [Fintype.card_fin]
    omega
  have anchor (i : Fin 4) : G.Adj (Q.vertex i) (P.vertex 5) :=
    (Finset.mem_filter.mp (show i∈row from all ▸ Finset.mem_univ _)).2
  have noTouch (z : Exterior P Q apart) : ¬G.Adj (P.vertex 0) z.val.val := by
    intro edge
    obtain ⟨a,za⟩ := covered z
    let turn (i : Fin 4) : Fin 4 := ⟨(a.val+i.val)%4,Nat.mod_lt _ (by decide)⟩
    have rotate : Function.Injective turn := by
      intro i j eq
      have same := congrArg Fin.val eq
      change (a.val+i.val)%4=(a.val+j.val)%4 at same
      exact Fin.ext (by omega)
    have first : turn 0=a := Fin.ext (by change (a.val+0)%4=a.val;omega)
    have clear (i : Fin 4) : Q.vertex (turn i)≠z.val.val := fun eq=>z.property (turn i) (Subtype.ext eq)
    have apartQ (i j : Fin 4) (ne : i≠j) : Q.vertex (turn i)≠Q.vertex (turn j) :=
      fun eq=>ne (rotate (Q.injective eq))
    let vertices := [z.val.val,Q.vertex (turn 0),Q.vertex (turn 1),Q.vertex (turn 2),Q.vertex (turn 3)]
    have once : vertices.Nodup := by
      simp [vertices,List.nodup_cons,fun i : Fin 4=>(clear i).symm,apartQ 0 1 (by decide),
        apartQ 0 2 (by decide),apartQ 0 3 (by decide),apartQ 1 2 (by decide),
        apartQ 1 3 (by decide),apartQ 2 3 (by decide)]
    have chain : Erdos556Splices.Chain G.Adj vertices :=
      .cons (first.symm ▸ za) (.cons (complete _ _ (fun eq=>by have := rotate eq; contradiction))
        (.cons (complete _ _ (fun eq=>by have := rotate eq; contradiction))
          (.cons (complete _ _ (fun eq=>by have := rotate eq; contradiction)) (.single _))))
    let T : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList vertices ⟨once,chain⟩ rfl
    have safe (i : Fin 26) (j : Fin 5) : P.vertex i≠T.vertex j := by
      have mem : T.vertex j∈vertices := List.getElem_mem _
      simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h|h <;> rw [h]
      · exact z.val.property i
      all_goals exact apart _ _
    exact standard (bridge_detour P T safe 0 5 (by decide) (by decide) (by decide) edge (anchor (turn 3)))
  have swapped (i j) : Q.vertex i≠P.vertex j := (apart j i).symm
  let x : Outside Q := ⟨P.vertex 0,fun i=>swapped i 0⟩
  let B := Exterior Q P swapped
  let E := {z : B // G.Adj (P.vertex 0) z.val.val}
  have none : IsEmpty E := ⟨fun w=>noTouch
    ⟨⟨w.val.val.val,fun j eq=>w.val.property j (Subtype.ext eq)⟩,fun j eq=>w.val.val.property j (congrArg Subtype.val eq)⟩
    w.property⟩
  have deg := minimum (P.vertex 0)
  rw [ShortWindowDetours.two_path_degree_split G Q P swapped x,
    exterior_rows G Q P swapped (fun _=>x) 0] at deg
  change δ≤contacts Q (P.vertex 0)+contacts P (P.vertex 0)+Fintype.card E at deg
  have zero := Fintype.card_eq_zero_iff.mpr none
  have first := contacts_bound Q (P.vertex 0)
  have second := contacts_at_vertex_bound (fun _ e=>G.irrefl e) P 0
  omega

#print axioms exclude
end Erdos556External.Even20ThreeCliqueSaturation
