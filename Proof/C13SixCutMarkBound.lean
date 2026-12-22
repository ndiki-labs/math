module
public meta import Lean.PrivateName
import all C13SixThirtyOneBipartite

/-! Christian Hissibini, private. Paths in the dense bipartite
remainder charge the marked vertices outside the retained shores. -/
namespace Erdos556External.C13SixCutMarkBound

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixGoodCut C13SixGoodCutContacts C13CliqueSixLongBudget
open C13CliqueTenRowLedger (row)
open C13PartitionEdgeLedger (symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "cutSolo%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianBipartiteRemainder
    `Erdos556External.C13HamiltonianBipartiteRemainder.solo))

macro "cutDegreeLower%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixGoodCut
    `Erdos556External.C13SixGoodCut.degree_lower))

macro "cutDefectSum%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixGoodCut
    `Erdos556External.C13SixGoodCut.defect_sum))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem defect_mono {P Q : Finset (Fin n)} (inc : P⊆Q) (x : Fin n) :
    defect G P x≤defect G Q x := by
  classical
  have eqP := Finset.card_filter_add_card_filter_not (s:=P) (fun y=>G.adj x y=true)
  have eqQ := Finset.card_filter_add_card_filter_not (s:=Q) (fun y=>G.adj x y=true)
  have inc' := Finset.card_le_card (Finset.filter_subset_filter (fun y=>¬G.adj x y=true) inc)
  change (row G P x).card+_=P.card at eqP
  change (row G Q x).card+_=Q.card at eqQ
  unfold defect
  omega

private theorem retained_routes {A B Z : Finset (Fin n)} (apart : Disjoint A B)
    (size : Z.card≤2) {t s : Nat}
    (left : max 6 (s+2)≤(kept G A B t).card) (right : 6≤B.card-2*t)
    {u v : Fin n} (hu : u∈kept G A B t) (hv : v∉Z)
    (fresh : Disjoint (kept G A B t) Z)
    (case : (v∈kept G A B t ∧ u≠v) ∨ v∈kept G B A s) :
    Nonempty (On (relation G) 4 u v (↑((A∪B)\Z) : Set (Fin n))) ∨
      Nonempty (On (relation G) 5 u v (↑((A∪B)\Z) : Set (Fin n))) := by
  classical
  let A' := A\Z
  let B' := B\Z
  have subA : A'⊆A := Finset.sdiff_subset
  have subB : B'⊆B := Finset.sdiff_subset
  have inc : kept G A B t⊆kept G A' B' t := by
    intro x hx
    obtain ⟨mem,cut⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,Finset.disjoint_left.mp fresh hx⟩,
      (defect_mono subB x).trans cut⟩
  have room := Finset.card_le_card inc
  have debt := Finset.card_le_card (show B∩Z⊆Z from Finset.inter_subset_right)
  have count : B'.card=B.card-(B∩Z).card := by rw [Finset.card_sdiff,Finset.inter_comm]
  have pair : 3≤B'.card-2*t := by omega
  have union : A'∪B'=(A∪B)\Z := by
    ext x
    simp only [A',B',Finset.mem_union,Finset.mem_sdiff]
    tauto
  rcases case with ⟨h,ne⟩|h
  · exact Or.inl (union ▸ even G (apart.mono subA subB) t (r:=2) (by decide)
      (by have := (le_max_left 6 (s+2)).trans left;omega) (by omega) (inc hu) (inc h) ne)
  have incB : v∈kept G B' A' s := by
    obtain ⟨mem,deficit⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,hv⟩,(defect_mono subA v).trans deficit⟩
  exact Or.inr (union ▸ odd G (apart.mono subA subB) t s (r:=2) (by decide)
    (by have := (le_max_left 6 (s+2)).trans left;omega) pair
    ((le_max_right 6 (s+2)).trans (left.trans room)) (inc hu) incB)

private theorem no_distinct_neighbours {W S : Finset (Fin n)} (C : Cut G S) (sub : S⊆W)
    (M : Shortest G f 6) (long : 11≤M.length) (out : ∀ x∈W,x∉Set.range f)
    {x y u v : Fin n} (hx : x∈marked G f W) (hy : y∈marked G f W)
    (noX : x∉good C) (noY : y∉good C)
    (hu : u∈good C) (hv : v∈good C) (xy : x≠y) (uv : u≠v)
    (xu : G.adj x u=true) (yv : G.adj y v=true) : False := by
  classical
  let Z : Finset (Fin n) := {x,y}
  have count : Z.card≤2 := by simp [Z,xy]
  have goodDis : Disjoint (good C) Z := Finset.disjoint_left.mpr (by
    intro w hw eq
    rcases Finset.mem_insert.mp eq with rfl|eq
    · exact noX hw
    rw [Finset.mem_singleton] at eq
    exact noY (eq ▸ hw))
  have build {k : Nat} (lower : 4≤k) (upper : k≤5)
      (P : On (relation G) k u v (↑(S\Z) : Set (Fin n))) : False := by
    have zx : x∉S\Z := by simp [Z]
    have zy : y∉S\Z := by simp [Z]
    have left : Disjoint ({x}:Set (Fin n)) (↑(S\Z):Set (Fin n)) :=
      Set.disjoint_left.mpr (by simpa using zx)
    let pre := connect (cutSolo% G x) P left xu
    have right : Disjoint (({x}:Set (Fin n))∪↑(S\Z)) ({y}:Set (Fin n)) := by
      apply Set.disjoint_left.mpr
      intro w hw eq
      rw [Set.mem_singleton_iff] at eq
      subst w
      exact hw.elim (fun h=>xy (Set.mem_singleton_iff.mp h).symm) zy
    let full := connect pre (cutSolo% G y) right ((G.symm _ _).trans yv)
    have inW (i : Fin (0+1+k+1+0+1)) : full.path.vertex i∈W := by
      rcases full.contained i with (hx'|hS)|hy'
      · have same := Set.mem_singleton_iff.mp hx'
        rw [same]
        exact (Finset.mem_filter.mp hx).1
      · exact sub (Finset.mem_sdiff.mp hS).1
      have same := Set.mem_singleton_iff.mp hy'
      rw [same]
      exact (Finset.mem_filter.mp hy).1
    have many := (Finset.mem_filter.mp hx).2
    have atY : 0<(attachments G f y).card := by have := (Finset.mem_filter.mp hy).2;omega
    obtain ⟨a,b,apart,first,last⟩ := distinct_labels many atY
    have tooShort := M.minimal (0+1+k+1+0) (by omega)
      ⟨x,y,a,b,apart,first,last,full.path,fun i=>out _ (inW i)⟩
    omega
  have vFree : v∉Z := Finset.disjoint_left.mp goodDis hv
  have aFresh : Disjoint (kept G C.A C.B C.t) Z := goodDis.mono_left (Finset.subset_union_left)
  have bFresh : Disjoint (kept G C.B C.A C.s) Z := goodDis.mono_left (Finset.subset_union_right)
  have forward {u v : Fin n} (hu : u∈kept G C.A C.B C.t) (hv : v∉Z)
      (choice : (v∈kept G C.A C.B C.t ∧ u≠v) ∨ v∈kept G C.B C.A C.s) :=
    retained_routes C.apart count C.leftRoom C.leftPair hu hv aFresh choice
  rcases Finset.mem_union.mp hu with a|b
  · have choice : (v∈kept G C.A C.B C.t ∧ u≠v) ∨ v∈kept G C.B C.A C.s :=
      (Finset.mem_union.mp hv).imp (fun h=>⟨h,uv⟩) id
    rcases forward a vFree choice with e|o
    · obtain ⟨P⟩ := e
      exact build (by decide) (by decide) (C.cover ▸ P)
    obtain ⟨P⟩ := o
    exact build (by decide) (by decide) (C.cover ▸ P)
  let cover : C.B∪C.A=S := (Finset.union_comm _ _).trans C.cover
  have choice : (v∈kept G C.B C.A C.s ∧ u≠v) ∨ v∈kept G C.A C.B C.t :=
    (Or.comm.mp (Finset.mem_union.mp hv)).imp (fun h=>⟨h,uv⟩) id
  rcases retained_routes C.apart.symm count C.rightRoom C.rightPair b vFree bFresh choice with e|o
  · obtain ⟨P⟩ := e
    exact build (by decide) (by decide) (cover ▸ P)
  obtain ⟨P⟩ := o
  exact build (by decide) (by decide) (cover ▸ P)

theorem paid {W S : Finset (Fin n)} (C : Cut G S) (sub : S⊆W)
    (M : Shortest G f 6) (long : 11≤M.length) (out : ∀ x∈W,x∉Set.range f)
    (clean : Disjoint (good C) (marked G f W)) {m : Nat}
    (left : m≤(kept G C.A C.B C.t).card) (right : m≤(kept G C.B C.A C.s).card) :
    ((marked G f W).card-(W.card-S.card)-1)*(m-1)≤2*totalDefect G C.A C.B := by
  classical
  let H := marked G f W
  let N := H∩S
  let T := N.filter (fun x=>(row G (good C) x).card≤1)
  let R := N.filter (fun x=>¬(row G (good C) x).card≤1)
  have missingOne : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨hxN,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyN,hyr⟩ := Finset.mem_filter.mp hy
    have hxH := (Finset.mem_inter.mp hxN).1
    have hyH := (Finset.mem_inter.mp hyN).1
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(row G (good C) y).card by omega)
    obtain ⟨u,hu,ne'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({v}:Finset (Fin n)).card<(row G (good C) x).card by simp;omega)
    obtain ⟨uGood,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vGood,yv⟩ := Finset.mem_filter.mp hv
    exact no_distinct_neighbours C sub M long out hxH hyH
      (fun h=>Finset.disjoint_left.mp clean h hxH) (fun h=>Finset.disjoint_left.mp clean h hyH)
      uGood vGood ne (by simpa using ne') xu yv
  have count : T.card+R.card=N.card := Finset.card_filter_add_card_filter_not
    (s:=N) (fun x=>(row G (good C) x).card≤1)
  have hW : H⊆W := Finset.filter_subset _ _
  have outside : H\S⊆W\S := Finset.sdiff_subset_sdiff_left S hW
  have nStock := Finset.card_le_card outside
  have split : (H\S).card=H.card-N.card := by rw [Finset.card_sdiff,Finset.inter_comm]
  have outsideStock : (W\S).card=W.card-S.card := Finset.card_sdiff_of_subset sub
  have lowerCount : H.card-(W.card-S.card)-1≤T.card := by omega
  let A := C.A
  let B := C.B
  have tSub : T⊆A∪B := by
    intro x hx
    have mem := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    rwa [C.cover]
  have countT : (T∩A).card+(T∩B).card=T.card := by
    rw [←Finset.card_union_of_disjoint (C.apart.mono Finset.inter_subset_right Finset.inter_subset_right),
      ←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr tSub]
  have rowPaid (P : Finset (Fin n)) {Q : Finset (Fin n)}
      (qSub : Q⊆P) (qGood : Q⊆good C) (qSize : m≤Q.card) {x : Fin n} (hx : x∈T) :
      m-1≤defect G P x := by
    have small := (Finset.mem_filter.mp hx).2
    change (row G (good C) x).card≤1 at small
    have room := Finset.card_le_card (Finset.filter_subset_filter (fun y=>G.adj x y=true) qGood)
    change (row G Q x).card≤(row G (good C) x).card at room
    have e : Q.card-defect G P x≤(row G Q x).card := (cutDegreeLower%) G qSub
    omega
  have sumA : (T∩A).card*(m-1)≤∑ x∈A,defect G B x := by
    have lower := Finset.sum_le_sum (s:=T∩A) (fun x hx=>rowPaid B (Finset.filter_subset _ _)
      Finset.subset_union_right right (Finset.mem_inter.mp hx).1)
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at lower
    exact lower.trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
  have sumB : (T∩B).card*(m-1)≤∑ x∈B,defect G A x := by
    have lower := Finset.sum_le_sum (s:=T∩B) (fun x hx=>rowPaid A (Finset.filter_subset _ _)
      Finset.subset_union_left left (Finset.mem_inter.mp hx).1)
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at lower
    exact lower.trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
  have eqA := (cutDefectSum%) G A B
  have eqB := (cutDefectSum%) G B A
  have e := symmetric G A B
  have a := (Nat.mul_le_mul_right (m-1) lowerCount).trans
    (show T.card*(m-1)≤(∑ x∈A,defect G B x)+(∑ x∈B,defect G A x) by
      rw [←countT,Nat.add_mul]
      exact Nat.add_le_add sumA sumB)
  change (H.card-(W.card-S.card)-1)*(m-1)≤2*totalDefect G A B
  unfold totalDefect
  rw [Nat.mul_comm B.card A.card,←e] at eqB
  omega

#print axioms paid
end Erdos556External.C13SixCutMarkBound

