module
import all C13SixBlockLongPath
import all C13SixDensePathShortcuts

/-! Christian Hissibini, private. A large dense block in the light
exterior supplies short paths between prescribed vertices, regardless
of whether the light graph is bipartite. -/
namespace Erdos556External.C13SixLargeLightCut

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem cap_rows {n : Nat} (G : Graph n) (H A : Finset (Fin n))
    (missing : ∀ x∈H,∀ y∈H,x≠y→∀ u∈A,∀ v∈A,G.adj x u=true→G.adj y v=true→u=v) :
    directed G H A≤max H.card A.card := by
  classical
  by_cases shared : ∃ x∈H,∃ y∈H,∃ u∈A,∃ v∈A,x≠y ∧ G.adj x u=true ∧ G.adj y v=true
  · obtain ⟨x,hx,y,hy,u,hu,v,hv,ne,xu,yv⟩ := shared
    have same := missing x hx y hy ne u hu v hv xu yv
    have rowCap (z : Fin n) (hz : z∈H) : (row G A z).card≤1 := by
      have small : row G A z⊆{u} := by
        intro w hw
        obtain ⟨wA,zw⟩ := Finset.mem_filter.mp hw
        apply Finset.mem_singleton.mpr
        by_cases eq : z=x
        · exact (missing z hz y hy (eq.symm ▸ ne) w wA v hv zw yv).trans same.symm
        exact missing z hz x hx eq w wA u hu zw xu
      exact (Finset.card_le_card small).trans_eq (Finset.card_singleton _)
    rw [directed_rows]
    have cost := Finset.sum_le_sum (s:=H) rowCap
    exact (by simpa using cost : ∑ z∈H,(row G A z).card≤H.card).trans (le_max_left _ _)
  push Not at shared
  have rowCap (z : Fin n) (hz : z∈A) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
    exact shared x xH y yH z hz z hz ne ((G.symm _ _).trans zx) ((G.symm _ _).trans zy)
  rw [symmetric G H A,directed_rows]
  have cost := Finset.sum_le_sum (s:=A) rowCap
  exact (by simpa using cost : ∑ z∈A,(row G H z).card≤A.card).trans (le_max_right _ _)

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n} (M : Shortest G f 6) (long : 11≤M.length)
    (W : Finset (Fin n)) (room : W.card≤31) (out : ∀ x∈W,x∉Set.range f)
    (avoid : ¬G.ContainsCycle 13) (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (target : Nat) (targetLow : 3≤target) :
    let H := marked G f W
    let L := W\H
    let e := G.edgeCountIn L.toList
    L.card≤27→target≤L.card→1≤H.card→H.card≤target→
    C13SixLightLargeBlock.budget (target-1) (L.card-1)<e→
    C13SixDensePathShortcuts.threshold L.card<e→
    3*L.card+L.card*(L.card-target)<e→
    directed G H L≤H.card*(L.card-target)+target := by
  classical
  intro H L e lRoom targetFit marks markFit allocate shortcuts dense
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  obtain ⟨B,bFit⟩ := C13SixLightLargeBlock.recruit G L lRoom avoid noSeven target targetLow targetFit allocate
  let A := Finset.univ.map B.label
  let F := G.induced B.label B.label.injective
  have aL : A⊆L := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact B.within i
  have aSize : A.card=B.order := by simp [A]
  have bRoom : B.order≤L.card := aSize ▸ Finset.card_le_card aL
  have cost := C13SixBlockLongPath.deletion_cost G L A aL
  have order : ((List.finRange B.order).map B.label).Perm A.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map B.label.injective) A.nodup_toList).mpr
    simp [A]
  have count := G.edgeCountIn_induced B.label B.label.injective (List.finRange B.order)
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm order] at count
  have fDense : 3*B.order<F.edgeCount := by
    rw [aSize,←count] at cost
    have upper := Nat.mul_le_mul_left L.card (Nat.sub_le_sub_left bFit L.card)
    change e≤F.edgeCount+L.card*(L.card-B.order) at cost
    omega
  have forbidden (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) (ne : x≠y)
      (u : Fin n) (hu : u∈A) (v : Fin n) (hv : v∈A) (xu : G.adj x u=true) (yv : G.adj y v=true) :
      u=v := by
    by_contra uv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    have diff : i≠j := fun eq=>uv (congrArg B.label eq)
    obtain ⟨l,lLow,⟨P⟩⟩ := C13SixBlockLongPath.paid F B.connected fDense diff
    let path : (relation G).SimplePath l (B.label i) (B.label j) := ⟨B.label∘P.vertex,
      B.label.injective.comp P.injective,congrArg B.label P.first,congrArg B.label P.last,P.consecutive⟩
    obtain ⟨k,lo,hi,⟨Q⟩⟩ := C13SixDensePathShortcuts.shorten G L lRoom avoid shortcuts
      ⟨l,lLow,⟨⟨path,fun u=>B.within (P.vertex u)⟩⟩⟩
    let X : On (relation G) 0 x x {x} := ⟨RamseyC9.Graph.SimplePath.single _ x,fun _=>rfl⟩
    let Y : On (relation G) 0 y y {y} := ⟨RamseyC9.Graph.SimplePath.single _ y,fun _=>rfl⟩
    have left : Disjoint ({x} : Set (Fin n)) (↑L : Set (Fin n)) :=
      Set.disjoint_singleton_left.mpr (Finset.disjoint_left.mp apart hx)
    have right : Disjoint (({x} : Set (Fin n))∪(↑L : Set (Fin n))) {y} := by
      apply Set.disjoint_left.mpr
      rintro w (eq|wl) rfl
      · exact ne eq.symm
      exact Finset.disjoint_left.mp apart hy wl
    let Z := connect (connect X Q left xu) Y right ((G.symm _ _).trans yv)
    have fresh (i : Fin (0+1+k+1+0+1)) : Z.path.vertex i∉Set.range f := by
      apply out
      rcases Z.contained i with (xAt|inL)|yAt
      · exact (show Z.path.vertex i=x from xAt).symm ▸ hW hx
      · exact lW inL
      exact (show Z.path.vertex i=y from yAt).symm ▸ hW hy
    have xMark := (Finset.mem_filter.mp hx).2
    have yMark := (Finset.mem_filter.mp hy).2
    obtain ⟨a,b,separate,atX,atY⟩ := distinct_labels (z:=y) xMark (by omega)
    have tooShort := M.minimal (0+1+k+1+0) (by omega) ⟨x,y,a,b,separate,atX,atY,Z.path,fresh⟩
    omega
  have small := cap_rows G H A forbidden
  have markSmall : H.card≤A.card := by omega
  rw [max_eq_right markSmall] at small
  let R := L\A
  have rSize : R.card=L.card-A.card := Finset.card_sdiff_of_subset aL
  have seam : Disjoint A R :=
    Finset.disjoint_left.mpr (fun _ a r=>(Finset.mem_sdiff.mp r).2 a)
  have union : A∪R=L := Finset.union_sdiff_of_subset aL
  have eR : directed G R H≤R.card*H.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=R) (fun x (_ : x∈R)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) H))).trans_eq (by simp)
  have cut : directed G H L=directed G H A+directed G R H := by
    rw [symmetric G H L,directed_rows,←union,Finset.sum_union seam,←directed_rows,←directed_rows,symmetric G A H]
  have scale : H.card*(L.card-A.card)+A.card=(H.card-1)*(L.card-A.card)+L.card := by
    conv_lhs => rw [show H.card=(H.card-1)+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  have slide := Nat.mul_le_mul_left (H.card-1) (Nat.sub_le_sub_left (show target≤A.card by omega) L.card)
  have back : H.card*(L.card-target)+target=(H.card-1)*(L.card-target)+L.card := by
    conv_lhs => rw [show H.card=(H.card-1)+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  rw [Nat.mul_comm R.card H.card,rSize] at eR
  rw [back]
  omega

#print axioms paid
end Erdos556External.C13SixLargeLightCut

