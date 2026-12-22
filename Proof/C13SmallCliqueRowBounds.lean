module
import all C13SmallCliqueRowPalettes

/-! Christian Hissibini, private. Pull the finite position bounds back
to real attachment rows, keeping the possible common endpoint anchor. -/
namespace Erdos556External.C13SmallCliqueRowBounds

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets C12CliqueExteriorPaths
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueCoreDebits
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13SmallCliqueEarGeometry (slots witnessed)
open C13SmallCliqueRowPalettes (quota exceptional allowed index fits collision)
open C13CliqueTenRowLedger (row by_image)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n}

private theorem exceptional_cap (S : Finset Nat) (size : ∀ i∈S,i ≤ 12)
    (gap : ∀ i∈S,∀ j∈S,i+3 ≤ j→6 ≤ j-i) : S.card ≤ 6 := by
  classical
  by_cases empty : S=∅
  · simp [empty]
  let lo := S.min' (Finset.nonempty_iff_ne_empty.mpr empty)
  have loS : lo∈S := Finset.min'_mem _ _
  let A := S.filter (fun u=>u ≤ lo+2)
  let R := S.filter (fun u=>lo+2 < u)
  have ar : S=A∪R := by
    ext i
    simp only [A,R,Finset.mem_union,Finset.mem_filter]
    by_cases yes : i∈S <;> simp [yes,le_or_gt]
  have aInterval : A⊆Finset.Icc lo (lo+2) := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  have aCap : A.card ≤ 3 := by
    have enough := Finset.card_le_card aInterval
    rw [Nat.card_Icc] at enough
    omega
  by_cases rEmpty : R=∅
  · rw [ar,rEmpty,Finset.union_empty]
    omega
  let mid := R.min' (Finset.nonempty_iff_ne_empty.mpr rEmpty)
  have midR : mid∈R := Finset.min'_mem _ _
  obtain ⟨midS,after⟩ := Finset.mem_filter.mp midR
  have loMid : 6 ≤ mid-lo := gap lo loS mid midS (by omega)
  let B := R.filter (fun u=>u ≤ mid+2)
  let C := R.filter (fun u=>mid+2 < u)
  have bc : R=B∪C := by
    ext i
    simp only [B,C,Finset.mem_union,Finset.mem_filter]
    by_cases yes : i∈R <;> simp [yes,le_or_gt]
  have bInterval : B⊆Finset.Icc mid (mid+2) := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
  have bCap : B.card ≤ 3 := by
    have enough := Finset.card_le_card bInterval
    rw [Nat.card_Icc] at enough
    omega
  by_cases cEmpty : C=∅
  · rw [ar,bc,cEmpty,Finset.union_empty]
    exact (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr cEmpty
  have vS := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have midV := gap mid midS v vS (by have := (Finset.mem_filter.mp hv).2;omega)
  have vTop := size v vS
  have loZero : lo=0 := by omega
  have midSix : mid=6 := by omega
  have vLast : v=12 := by omega
  have aSmall : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have pinned (i : Nat) (hi : i∈A) : i=0 := by
      have top := (Finset.mem_Icc.mp (aInterval hi)).2
      have iS := (Finset.mem_filter.mp hi).1
      have far := gap i iS mid midS (by omega)
      omega
    intro i hi j hj
    exact (pinned i hi).trans (pinned j hj).symm
  have bSmall : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have pinned (i : Nat) (hi : i∈B) : i=6 := by
      have range := Finset.mem_Icc.mp (bInterval hi)
      have iS := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have far := gap i iS v vS (by omega)
      omega
    intro i hi j hj
    exact (pinned i hi).trans (pinned j hj).symm
  have cSmall : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have pinned (i : Nat) (hi : i∈C) : i=12 := by
      have after := (Finset.mem_filter.mp hi).2
      have iS := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have far := gap mid midS i iS (by omega)
      have top := size i iS
      omega
    intro i hi j hj
    exact (pinned i hi).trans (pinned j hj).symm
  rw [ar,bc]
  have sum : (A∪(B∪C)).card ≤ A.card+(B.card+C.card) :=
    (Finset.card_union_le A (B∪C)).trans (Nat.add_le_add_left (Finset.card_union_le B C) A.card)
  exact sum.trans (by omega)

private theorem indexed {T : Triangular G} (brief : T.route.length ≤ 22)
    (S : Finset Nat) (transformed : ∀ i∈S,i ≤ T.route.length)
    (gaps : ∀ i∈S,∀ j∈S,i+3 ≤ j→T.route.length+3-threshold T.a ≤ j-i) (mode : Fin 3)
    (left : mode.val ≥ 1→∀ i∈S,¬(threshold T.a ≤ i+1 ∧ i+1 < T.route.length))
    (right : mode.val=2→∀ i∈S,¬(threshold T.a ≤ T.route.length-i+1 ∧ T.route.length-i+1 < T.route.length)) :
    S.card ≤ quota mode := by
  classical
  let q : Fin 12 := ⟨T.route.length-11,by have := T.long;omega⟩
  have length : q.val+11=T.route.length := by
    have := T.long
    change T.route.length-11+11=T.route.length
    omega
  by_cases special : exceptional T.a q mode
  · obtain ⟨hA,hQ,hM⟩ := special
    have pT : T.route.length=12 := by rw [←length,hQ];rfl
    have thresholdT : threshold T.a=9 := by rw [hA];rfl
    rw [hM]
    change S.card ≤ 6
    exact exceptional_cap S (fun i hi=>pT ▸ transformed i hi)
      (fun i hi j hj big=>by have h := gaps i hi j hj big;rw [pT,thresholdT] at h;exact h)
  let w (i : ↥S) : Fin 23 := ⟨i.val,by have := transformed i.val i.property;omega⟩
  have take (i : ↥S) : allowed T.a q mode (w i) := by
    unfold allowed
    rw [length]
    exact ⟨transformed i.val i.property,fun h=>left h _ i.property,fun h=>right h _ i.property⟩
  let f (i : ↥S) : Fin (quota mode) := ⟨index T.a q mode (w i),fits T.a q mode special _ (take i)⟩
  have separate {i j : ↥S} (increasing : i.val < j.val) (eq : f i=f j) : False := by
    have same := congrArg Fin.val eq
    have rule := collision T.a q mode special (w i) (w j)
      (show (w i).val < (w j).val from increasing) (take i) (take j) same
    have low : 3 ≤ j.val-i.val := rule.1
    have high : j.val-i.val ≤ q.val+13-threshold T.a := rule.2
    have contradiction := gaps i.val i.property j.val j.property (by omega)
    omega
  have once : Function.Injective f := by
    intro i j same
    rcases lt_trichotomy i.val j.val with smaller|equal|larger
    · exact (separate smaller same).elim
    · exact Subtype.ext equal
    exact (separate larger same.symm).elim
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f once

private theorem sides (T : Triangular G) {z : Fin n} (out : z∈exterior T) {i : Fin (T.route.length+1)}
    (edge : G.adj z (T.route.route.path.vertex i)=true)
    {c : Fin (clique T.a)} (contact : G.adj z (T.vertices c)=true) :
    (c≠T.route.route.a→¬(threshold T.a ≤ i.val+1 ∧ i.val+1 < T.route.length)) ∧
    (c≠T.route.route.b→¬(threshold T.a ≤ T.route.length-i.val+1 ∧ T.route.length-i.val+1 < T.route.length)) := by
  let M := T.route
  let R := M.route
  let P := R.path
  have same : M.length=T.route.length := rfl
  have clean : z∉Set.range T.vertices :=
    (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out
  have fresh : z∉Set.range P.vertex :=
    (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out
  let single : On (relation G) 0 z z ({z} : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩
  have apart (a b : Fin (M.length+1)) : Disjoint ({z} : Set (Fin n)) (Interval P a b) :=
    Set.disjoint_singleton_left.mpr (fun ⟨j,_,_,eq⟩=>fresh ⟨j,eq⟩)
  constructor
  · rintro different ⟨lo,hi⟩
    let A : On (relation G) i.val (P.vertex 0) (P.vertex i) (Interval P 0 i) := by
      simpa only [Fin.val_zero,Nat.sub_zero] using segment P 0 i (Nat.zero_le _)
    let B : On (relation G) i.val (P.vertex i) (P.vertex 0) (Interval P 0 i) :=
      ⟨A.path.reverse,fun j=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using A.contained j.rev⟩
    let E := connect single B (apart 0 i) edge
    let W := E.path.reframe rfl P.first
    have inside (j : Fin (0+1+i.val+1)) : W.vertex j∉Set.range T.vertices := by
      rcases E.contained j with eq|⟨s,_,_,eq⟩
      · exact eq.symm ▸ clean
      exact eq ▸ R.exterior s
    have fits : threshold T.a ≤ 0+1+i.val := by omega
    have impossible := M.minimal _ fits ⟨z,R.x,c,R.a,different,contact,R.first,W,inside⟩
    omega
  rintro different ⟨lo,hi⟩
  let B := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let E := connect single B (apart i (Fin.last M.length)) edge
  let W := E.path.reframe rfl P.last
  have inside (j : Fin (0+1+(M.length-i.val)+1)) : W.vertex j∉Set.range T.vertices := by
    rcases E.contained j with eq|⟨s,_,_,eq⟩
    · exact eq.symm ▸ clean
    exact eq ▸ R.exterior s
  have fits : threshold T.a ≤ 0+1+(M.length-i.val) := by omega
  have impossible := M.minimal _ fits ⟨z,R.y,c,R.b,different,contact,R.last,W,inside⟩
  omega

private theorem size_slot {T : Triangular G} {z : Fin n} {j : Nat} (hj : j∈slots T.route z) :
    j ≤ T.route.length := by
  obtain ⟨i,rfl,_⟩ := (witnessed T.route z j).mp hj
  exact Nat.le_of_lt_succ i.isLt

private theorem sep_slot {T : Triangular G} {z : Fin n} (out : z∈exterior T)
    {i j : Nat} (hi : i∈slots T.route z) (hj : j∈slots T.route z) (gap : i+3 ≤ j) :
    T.route.length+3-threshold T.a ≤ j-i :=
  C13SmallCliqueEarGeometry.separated T.route
    ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out)
    ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out) hi hj gap

theorem any (T : Triangular G) (brief : T.route.length ≤ 22) {z : Fin n} (out : z∈exterior T) :
    (slots T.route z).card ≤ 6 :=
  indexed brief _ (fun _ h=>size_slot h) (fun _ hi _ hj=>sep_slot out hi hj) 0 (by intro h;omega) (by intro h;omega)

theorem attached_row (T : Triangular G) (brief : T.route.length ≤ 22) {z : Fin n}
    (out : z∈exterior T) (touch : 0 < (attachments G T.vertices z).card) :
    (slots T.route z).card ≤ 5 := by
  classical
  obtain ⟨c,hc⟩ := Finset.card_pos.mp touch
  by_cases near : c≠T.route.route.a
  · have left (j : Nat) (hj : j∈slots T.route z) :
        ¬(threshold T.a ≤ j+1 ∧ j+1 < T.route.length) := by
      obtain ⟨i,rfl,edge⟩ := (witnessed T.route z j).mp hj
      exact (sides T out edge (attached hc)).1 near
    exact indexed brief _ (fun _ h=>size_slot h) (fun _ hi _ hj=>sep_slot out hi hj) 1
      (fun _=>left) (by intro h;omega)
  have right : c≠T.route.route.b := by
    intro equal
    exact T.route.route.distinct ((not_ne_iff.mp near).symm.trans equal)
  let S := slots T.route z
  let flip (i : Nat) := T.route.length-i
  let A := S.image flip
  have order {i : Nat} (hi : i∈S) : i ≤ T.route.length := size_slot hi
  have equal : A.card=S.card :=
    Finset.card_image_of_injOn (fun i hi j hj same=>by
      have iFit := order hi
      have jFit := order hj
      change T.route.length-i=T.route.length-j at same
      omega)
  have size (i : Nat) (hi : i∈A) : i ≤ T.route.length := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Nat.sub_le _ _
  have sep (i : Nat) (hi : i∈A) (j : Nat) (hj : j∈A) :
      i+3 ≤ j→T.route.length+3-threshold T.a ≤ j-i := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    have a := order hu
    have b := order hv
    intro gap
    change T.route.length-u+3 ≤ T.route.length-v at gap
    have pay := sep_slot out hv hu (by omega)
    change T.route.length+3-threshold T.a ≤ (T.route.length-v)-(T.route.length-u)
    omega
  have left (i : Nat) (hi : i∈A) : ¬(threshold T.a ≤ i+1 ∧ i+1 < T.route.length) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,rfl,edge⟩ := (witnessed T.route z j).mp hj
    exact (sides T out edge (attached hc)).2 right
  change S.card ≤ 5
  rw [←equal]
  exact indexed brief A size sep 1 (fun _=>left) (by intro h;omega)

theorem marked_row (T : Triangular G) (brief : T.route.length ≤ 22) {z : Fin n} (mark : z∈marked T) :
    (slots T.route z).card ≤ 4 := by
  have out := (Finset.mem_filter.mp mark).1
  have both (j : Nat) (hj : j∈slots T.route z) :
      (¬(threshold T.a ≤ j+1 ∧ j+1 < T.route.length)) ∧
      (¬(threshold T.a ≤ T.route.length-j+1 ∧ T.route.length-j+1 < T.route.length)) := by
    obtain ⟨i,rfl,edge⟩ := (witnessed T.route z j).mp hj
    obtain ⟨l,lne,lc⟩ := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
      T mark T.route.route.a
    obtain ⟨r,rne,rc⟩ := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors)
      T mark T.route.route.b
    exact ⟨(sides T out edge lc).1 lne,(sides T out edge rc).2 rne⟩
  exact indexed brief _ (fun _ h=>size_slot h) (fun _ hi _ hj=>sep_slot out hi hj) 2
    (fun _ j hj=>(both j hj).1) (fun _ j hj=>(both j hj).2)

#print axioms any
#print axioms attached_row
#print axioms marked_row
end Erdos556External.C13SmallCliqueRowBounds
