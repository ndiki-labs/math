module
import Mathlib.Data.Finset.Basic
import all C13DenseCutElevenPaths
import all C13Order45Dense30
import all C13Order48TriangleElevenExteriorBlock

/-! Remove a vertex from a dense exterior and close an exact C13
if the exposed bipartite cut connects its attachments. -/
namespace Erdos556External.C13DenseRemainderDeletion

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev Bip {n : Nat} (G : Graph n) (S : Finset (Fin n)) :=
  (relation (inducedExterior G S)).Bipartite

abbrev NoSeven {n : Nat} (G : Graph n) :=
  ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true

theorem delete_edges {n : Nat} (G : Graph n) (S : Finset (Fin n)) {v : Fin n} (hv : v∈S) :
    G.edgeCountIn S.toList=G.edgeCountIn (S.erase v).toList+(row G S v).card := by
  classical
  have apart : Disjoint ({v} : Finset (Fin n)) (S.erase v) := by simp
  have cover : ({v} : Finset (Fin n)) ∪ S.erase v=S := by
    rw [Finset.singleton_union,Finset.insert_erase hv]
  have tally := (liveEdgeSplit%) G {v} (S.erase v) apart
  rw [cover,directed_rows,Finset.sum_singleton] at tally
  have singleton : G.edgeCountIn ({v} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
  have row_eq : row G (S.erase v) v=row G S v := by
    ext x
    simp only [row,Finset.mem_filter,Finset.mem_erase]
    constructor
    · exact fun h=>⟨h.1.2,h.2⟩
    rintro ⟨hx,edge⟩
    exact ⟨⟨fun eq=>(relation G).loopless v (eq ▸ edge),hx⟩,edge⟩
  rw [singleton,Nat.zero_add,row_eq] at tally
  exact tally

theorem readDegree {n : Nat} (G : Graph n) {S : Finset (Fin n)}
    (p : Nat) (minimum : ∀ v∈S,p≤(row G S v).card) (u : Fin n) :
    ∀ v∈S.erase u,p-1≤(row G (S.erase u) v).card := by
  intro v hv
  have bound := minimum v (Finset.mem_of_mem_erase hv)
  have saved : row G (S.erase u) v=(row G S v).erase u := by
    ext z
    simp only [row,Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [saved]
  by_cases h : u∈row G S v
  · rw [Finset.card_erase_of_mem h]
    omega
  rw [Finset.erase_eq_of_notMem h]
  omega

theorem dense_is_bip {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (lo : 13≤S.card) (hi : S.card≤49) (avoid : ¬G.ContainsCycle 13) (noSeven : NoSeven G)
    (dense : C13SixLightCircumference.cap S.card<G.edgeCountIn S.toList) : Bip G S := by
  by_contra odd
  let F := inducedExterior G S
  let v := exteriorEmbedding S
  have small : C13SixLightCircumference.NoSeven (relation F) := by
    rintro ⟨f,complete⟩
    exact noSeven ⟨f.trans v,complete⟩
  have free : ¬F.ContainsCycle 13 := by
    rintro ⟨f,inj,edges⟩
    exact avoid ⟨v∘f,v.injective.comp inj,edges⟩
  have cap := C13SixLightCircumference.nonBipartite F lo hi small odd free
  rw [(oldExteriorEdges%) G S] at cap
  exact (Nat.not_lt_of_ge cap) dense

theorem of_parts {n : Nat} {G : Graph n} {S A B : Finset (Fin n)}
    (cover : A∪B=S) (apart : Disjoint A B)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (qb : ∀ x∈B,∀ y∈B,G.adj x y≠true) :
    Bip G S := by
  classical
  let v := exteriorEmbedding S
  refine ⟨fun x=>decide (v x∈A),?_⟩
  intro x y edge equal
  have xIn : v x∈A∪B := by rw [cover];exact (oldExteriorMem%) S x
  have yIn : v y∈A∪B := by rw [cover];exact (oldExteriorMem%) S y
  by_cases first : v x∈A
  · have last : v y∈A := by
      have same : true=decide (v y∈A) := by simpa only [decide_eq_true first] using equal
      exact of_decide_eq_true same.symm
    exact qa _ first _ last edge
  have notA : v y∉A := by
    intro last
    simp only [decide_eq_false first,decide_eq_true last,Bool.false_eq_true] at equal
  exact qb _ ((Finset.mem_union.mp xIn).resolve_left first)
    _ ((Finset.mem_union.mp yIn).resolve_left notA) edge

theorem add_vertex {n : Nat} (G : Graph n) {S A B : Finset (Fin n)} {v : Fin n} (hv : v∈S)
    (cover : A∪B=S.erase v) (apart : Disjoint A B)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (qb : ∀ x∈B,∀ y∈B,G.adj x y≠true)
    (paths : ∀ x∈A,∀ y∈B,Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))))
    (avoid : ¬G.ContainsCycle 13) : Bip G S := by
  have cut : Disjoint (↑(A∪B) : Set (Fin n)) ({v} : Set (Fin n)) := Set.disjoint_left.mpr (by
    intro w hw hw'
    have equal : w=v := Set.mem_singleton_iff.mp hw'
    exact (Finset.mem_erase.mp (cover ▸ hw : w∈S.erase v)).1 equal)
  have missing : (∀ x∈A,G.adj v x≠true) ∨ (∀ y∈B,G.adj v y≠true) := by
    by_contra absent
    push Not at absent
    obtain ⟨⟨x,hx,vx⟩,⟨y,hy,vy⟩⟩ := absent
    obtain ⟨P⟩ := paths x hx y hy
    let V : On (relation G) 0 v v ({v} : Set (Fin n)) :=
      ⟨RamseyC9.Graph.SimplePath.single _ _,fun _=>Set.mem_singleton _⟩
    exact avoid (closes G (connect P V cut ((relation G).symmetric vy)) vx)
  have vNot : v∉A∪B := by rw [cover];simp
  have assemble {C D : Finset (Fin n)} (cover' : C∪D=S.erase v) (apart' : Disjoint C D)
      (qc : ∀ x∈C,∀ y∈C,G.adj x y≠true) (qd : ∀ x∈D,∀ y∈D,G.adj x y≠true)
      (stand : ∀ x∈C,G.adj v x≠true) : Bip G S := by
    apply of_parts (A:=insert v C) (B:=D)
    · rw [Finset.insert_union,cover',Finset.insert_erase hv]
    · refine Finset.disjoint_left.mpr (fun x hx hd=>?_ )
      rcases Finset.mem_insert.mp hx with rfl|hc
      · exact (Finset.mem_erase.mp (cover' ▸ Finset.mem_union_right C hd)).1 rfl
      exact Finset.disjoint_left.mp apart' hc hd
    · intro x hx y hy edge
      rcases Finset.mem_insert.mp hx with rfl|cx <;> rcases Finset.mem_insert.mp hy with rfl|cy
      · exact (relation G).loopless _ edge
      · exact stand y cy edge
      · exact stand x cx ((relation G).symmetric edge)
      exact qc x cx y cy edge
    exact qd
  rcases missing with intact|intact
  · exact assemble cover apart qa qb intact
  exact assemble (by rwa [Finset.union_comm]) apart.symm qb qa intact

theorem when_edges {n : Nat} (G : Graph n) (S : Finset (Fin n)) {v : Fin n}
    (hv : v∈S) (size : (S.erase v).card=28) (avoid : ¬G.ContainsCycle 13) (noSeven : NoSeven G)
    (dense : 184≤G.edgeCountIn (S.erase v).toList) : Bip G S := by
  have cap : C13SixLightCircumference.cap (S.erase v).card=183 := by rw [size];decide +kernel
  have bip := dense_is_bip G (S.erase v) (by omega) (by omega) avoid noSeven (by omega)
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G (S.erase v) bip
  have tally := (denseThirtyCross%) G apart cover qa qb
  have count := Finset.card_union_of_disjoint apart
  rw [cover,size] at count
  rw [tally] at dense
  exact add_vertex G hv cover apart qa qb (fun x hx y hy=>
    C13DenseCutElevenPaths.from_edges G apart count.symm dense hx hy) avoid

private theorem min_paths {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (d : Nat) (regime : (A.card+B.card=27 ∧ d=11) ∨ (A.card+B.card=28 ∧ d=12))
    (minimum : ∀ v∈A∪B,d≤(row G (A∪B) v).card) (sizes : A.card≤B.card)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (qb : ∀ x∈B,∀ y∈B,G.adj x y≠true) :
    ∀ x∈A,∀ y∈B,Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  have a_row {v : Fin n} (hv : v∈A) : row G (A∪B) v=row G B v := by
    ext z
    simp only [row,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨side,edge⟩=>⟨side.resolve_left (fun h=>qa v hv z h edge),edge⟩,
           fun ⟨side,edge⟩=>⟨Or.inr side,edge⟩⟩
  have b_row {v : Fin n} (hv : v∈B) : row G (A∪B) v=row G A v := by
    ext z
    simp only [row,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨side,edge⟩=>⟨side.resolve_right (fun h=>qb v hv z h edge),edge⟩,
           fun ⟨side,edge⟩=>⟨Or.inl side,edge⟩⟩
  have bPositive : 0<B.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp bPositive
  have aMin : d≤A.card :=
    (b_row hv ▸ minimum v (Finset.mem_union_right _ hv)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  let t := B.card-d
  have allA : C13SixGoodCut.kept G A B t=A := by
    apply Finset.filter_true_of_mem
    intro z hz
    have stock := minimum z (Finset.mem_union_left _ hz)
    rw [a_row hz] at stock
    unfold C13SixGoodCut.defect
    omega
  have allB : C13SixGoodCut.kept G B A t=B := by
    apply Finset.filter_true_of_mem
    intro z hz
    have stock := minimum z (Finset.mem_union_right _ hz)
    rw [b_row hz] at stock
    unfold C13SixGoodCut.defect
    omega
  intro x hx y hy
  have hX : x∈C13SixGoodCut.kept G A B t := allA.symm ▸ hx
  have hY : y∈C13SixGoodCut.kept G B A t := allB.symm ▸ hy
  exact C13SixGoodCut.odd G apart t t (r:=5) (by decide) (by rw [allA];omega)
    (by dsimp [t];omega) (by rw [allA];dsimp [t];omega) hX hY

theorem when_minimum {n : Nat} (G : Graph n) (S : Finset (Fin n)) {v : Fin n}
    (hv : v∈S) (d : Nat)
    (regime : ((S.erase v).card=27 ∧ d=11) ∨ ((S.erase v).card=28 ∧ d=12))
    (bip : Bip G (S.erase v)) (minimum : ∀ w∈S.erase v,d≤(row G (S.erase v) w).card)
    (avoid : ¬G.ContainsCycle 13) : Bip G S := by
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G (S.erase v) bip
  have count := Finset.card_union_of_disjoint apart
  rw [cover] at count
  rw [count] at regime
  rw [←cover] at minimum
  apply add_vertex G hv cover apart qa qb _ avoid
  intro x hx y hy
  by_cases small : A.card≤B.card
  · exact min_paths G apart d regime minimum small qa qb x hx y hy
  rw [Finset.union_comm] at minimum
  rw [Nat.add_comm] at regime
  obtain ⟨P⟩ := min_paths G apart.symm d regime minimum (by omega) qb qa y hy x hx
  exact ⟨⟨P.path.reverse,fun i=>by
    rw [Finset.union_comm]
    exact P.contained i.rev⟩⟩

#print axioms when_edges
#print axioms when_minimum
end Erdos556External.C13DenseRemainderDeletion
