module
import Mathlib.Data.Finset.Basic
import all C13DenseRemainderDeletion

/-! The 13-degree vertices of a 29-vertex exterior see thirteen vertices
on the other shore. One edge in that shore closes a C13, except when a
vertex with no contacts can be moved to the independent shore. -/
namespace Erdos556External.C13TwentyNineContactCut

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed diagonal)
open C12ShortCircumference (relation)
open C13DenseRemainderDeletion (Bip delete_edges of_parts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem row_erase {n : Nat} (G : Graph n) (S : Finset (Fin n)) (u v : Fin n) :
    row G (S.erase u) v=(row G S v).erase u := by
  ext z
  simp only [row,Finset.mem_filter,Finset.mem_erase]
  tauto

private theorem erase_loss {α : Type*} [DecidableEq α] (C : Finset α) (x : α) :
    C.card≤(C.erase x).card+1 := by
  by_cases h : x∈C
  · rw [Finset.card_erase_add_one h]
  rw [Finset.erase_eq_of_notMem h]
  omega

private theorem row_union {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (v : Fin n) :
    row G (A∪B) v=row G A v∪row G B v := by
  ext z
  simp only [row,Finset.mem_filter,Finset.mem_union]
  tauto

private theorem no_edge {n : Nat} (G : Graph n) {S : Finset (Fin n)}
    (empty : G.edgeCountIn S.toList=0) : ∀ x∈S,∀ y∈S,G.adj x y≠true := by
  intro x hx y hy edge
  have one : 1≤(row G S x).card := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,edge⟩⟩
  have lower := Finset.single_le_sum (f:=fun v=>(row G S v).card) (fun _ _=>Nat.zero_le _) hx
  rw [←directed_rows,diagonal,empty] at lower
  omega

private theorem path_on_cut {n : Nat} (G : Graph n) {A B : Finset (Fin n)}
    (apart : Disjoint A B) (aRoom : 14≤A.card) (bRoom : B.card≤15)
    (cross : ∀ x∈A,13≤(row G B x).card)
    {u v : Fin n} (hu : u∈B) (hv : v∈B) (unequal : u≠v)
    {a b : Fin n} (aIn : a∈A) (bIn : b∈A) (distinct : a≠b)
    (ua : G.adj u a=true) (vb : G.adj v b=true) (uv : G.adj u v=true) :
    G.ContainsCycle 13 := by
  let C := (B.erase u).erase v
  have cSub : C⊆B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have cSize : C.card=B.card-2 := by
    dsimp [C]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨unequal.symm,hv⟩),
      Finset.card_erase_of_mem hu]
    omega
  have money (x : Fin n) (hx : x∈A) : 11≤(row G C x).card := by
    have full := cross x hx
    dsimp [C]
    rw [row_erase,row_erase]
    have paid := erase_loss ((row G B x).erase u) v
    have old := erase_loss (row G B x) u
    omega
  have contact (x : Fin n) (hx : x∈A) (y : Fin n) (hy : y∈A) (_ : x≠y) :
      5≤(row G C x∩row G C y).card := by
    have union := Finset.card_union_add_card_inter (row G C x) (row G C y)
    have size : (row G C x∪row G C y).card≤C.card := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun z=>G.adj x z=true) C)
      (Finset.filter_subset (fun z=>G.adj y z=true) C))
    have l := money x hx
    have r := money y hy
    omega
  obtain ⟨P⟩ := C13SixDenseCutPaths.even_path G A C (apart.mono (fun _ h=>h) cSub)
    (r:=5) (by decide) (by omega) contact aIn bIn distinct
  have none {w : Fin n} (hw : w∈B) (notC : w∉C) : w∉A∪C := by
    intro hit
    rcases Finset.mem_union.mp hit with left|right
    · exact Finset.disjoint_left.mp apart left hw
    exact notC right
  have uOut : u∉A∪C := none hu (fun h=> (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
  have vOut : v∉A∪C := none hv (fun h=> (Finset.mem_erase.mp h).1 rfl)
  let U : On (relation G) 0 u u ({u} : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single _ _,fun _=>Set.mem_singleton _⟩
  let V : On (relation G) 0 v v ({v} : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single _ _,fun _=>Set.mem_singleton _⟩
  have first : Disjoint ({u} : Set (Fin n)) (↑(A∪C) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun w h hw=>uOut ((Set.mem_singleton_iff.mp h) ▸ hw))
  have next : Disjoint (({u} : Set (Fin n))∪↑(A∪C)) ({v} : Set (Fin n)) := by
    intro D h₁ h₂ w h
    have eq : w=v := Set.mem_singleton_iff.mp (h₂ h)
    rcases (h₁ h : w∈({u} : Set (Fin n))∪↑(A∪C)) with left|middle
    · exact unequal ((Set.mem_singleton_iff.mp left).symm.trans eq)
    exact vOut (eq ▸ middle)
  exact closes G (connect (connect U P first ua) V next ((relation G).symmetric vb))
    ((relation G).symmetric uv)

theorem bipartite {n : Nat} (G : Graph n) {S A B : Finset (Fin n)}
    (cover : A∪B=S) (apart : Disjoint A B) (aRoom : 14≤A.card) (bRoom : B.card≤15)
    (edges : G.edgeCountIn B.toList≤14)
    (high : ∀ v∈B,14≤(row G S v).card)
    (cross : ∀ x∈A,13≤(row G B x).card)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (avoid : ¬G.ContainsCycle 13) : Bip G S := by
  have highIn (v : Fin n) (hv : v∈B) : 14≤(row G A v).card+(row G B v).card := by
    have money := high v hv
    have rows : Disjoint (row G A v) (row G B v) :=
      apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [←cover,row_union,Finset.card_union_of_disjoint rows] at money
    exact money
  by_cases zero : ∃ v∈B,(row G A v).card=0
  · obtain ⟨v,hv,noA⟩ := zero
    have cap := highIn v hv
    have tally := delete_edges G B hv
    have new : G.edgeCountIn (B.erase v).toList=0 := by omega
    have letters : insert v A∪B.erase v=S := by
      rw [Finset.insert_union,Finset.union_comm A,←Finset.insert_union,Finset.insert_erase hv,Finset.union_comm,cover]
    have split : Disjoint (insert v A) (B.erase v) := Finset.disjoint_left.mpr (by
      intro z ha hb
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (Finset.mem_erase.mp hb).1 rfl
      exact (Finset.disjoint_left.mp apart) ha (Finset.mem_of_mem_erase hb))
    have stable : ∀ x∈insert v A,∀ y∈insert v A,G.adj x y≠true := by
      have outside {z : Fin n} (hz : z∈A) (vz : G.adj v z=true) : False := by
        have pos : 0<(row G A v).card := Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,vz⟩⟩
        omega
      intro x hx y hy edge
      rcases Finset.mem_insert.mp hx with rfl|a <;> rcases Finset.mem_insert.mp hy with rfl|b
      · exact (relation G).loopless _ edge
      · exact outside b edge
      · exact outside a ((relation G).symmetric edge)
      exact qa _ a _ b edge
    exact of_parts letters split stable (no_edge G new)
  have positive (v) (hv : v∈B) : 0<(row G A v).card := by
    by_contra! none
    exact zero ⟨v,hv,by omega⟩
  apply of_parts cover apart qa
  intro u hu v hv uv
  have unequal : u≠v := fun eq=>(relation G).loopless u (eq.symm ▸ uv)
  have oneLarge : 2≤(row G A u).card ∨ 2≤(row G A v).card := by
    by_contra! both
    have payU := highIn u hu
    have payV := highIn v hv
    have eU := delete_edges G B hu
    have vLive : v∈B.erase u := Finset.mem_erase.mpr ⟨unequal.symm,hv⟩
    have eV := delete_edges G (B.erase u) vLive
    rw [row_erase] at eV
    have gap := erase_loss (row G B v) u
    omega
  have anchor (C : Finset (Fin n)) (many : 2≤C.card) (k : Fin n) :
      ∃ a∈C,a≠k := by
    have avail : 0<(C.erase k).card := by
      have h := erase_loss C k
      omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp avail
    exact ⟨a,(Finset.mem_erase.mp ha).2,(Finset.mem_erase.mp ha).1⟩
  have distinctAnchors : ∃ a∈row G A u,∃ b∈row G A v,a≠b := by
    rcases oneLarge with left|right
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (positive v hv)
      obtain ⟨a,ha,ne⟩ := anchor (row G A u) left b
      exact ⟨a,ha,b,hb,ne⟩
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (positive u hu)
    obtain ⟨b,hb,ne⟩ := anchor (row G A v) right a
    exact ⟨a,ha,b,hb,ne.symm⟩
  obtain ⟨a,ha,b,hb,ne⟩ := distinctAnchors
  exact avoid (path_on_cut G apart aRoom bRoom cross hu hv unequal
    (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ne
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 uv)

#print axioms bipartite
end Erdos556External.C13TwentyNineContactCut
