module
import all C47DenseShortPath
import all Erdos556External.SeparatorGeometry
import all Erdos556.IndexedPaths

namespace Erdos556External.C43TerminalRoute
open Erdos556 SimpleGraph OddWindows SeparatorGeometry
open scoped Classical
universe u
set_option autoImplicit false

def Routed {V : Type u} (G : SimpleGraph V) (T : Finset V) (lo hi : Nat) : Prop :=
  ∃ x∈T,∃ y∈T,x≠y ∧ ∃ length,lo≤length ∧ length≤hi ∧ Nonempty (ComponentPath G length x y)

private theorem edge_of_one {V : Type u} {G : SimpleGraph V} {x y : V}
    (P : Path G.Adj 2) (start : P.vertex 0=x) (finish : P.vertex 1=y) : G.Adj x y := by
  have edge : G.Adj (P.vertex 0) (P.vertex 1) := P.step ⟨0,by decide⟩
  rwa [start,finish] at edge

private theorem common_of_two {V : Type u} {G : SimpleGraph V} {x y : V}
    (P : Path G.Adj 3) (start : P.vertex 0=x) (finish : P.vertex 2=y) :
    ∃ z,G.Adj x z ∧ G.Adj z y := by
  refine ⟨P.vertex 1,?_,?_⟩
  · have edge : G.Adj (P.vertex 0) (P.vertex 1) := P.step ⟨0,by decide⟩
    rwa [start] at edge
  have edge : G.Adj (P.vertex 1) (P.vertex 2) := P.step ⟨1,by decide⟩
  rwa [finish] at edge

private theorem route_two {V : Type u} {G : SimpleGraph V} {T : Finset V}
    {a b c : V} (onA : a∈T) (onC : c∈T) (ab : G.Adj a b) (bc : G.Adj b c) (ac : a≠c)
    {lo hi : Nat} (floor : lo≤2) (roof : 2≤hi) : Routed G T lo hi := by
  classical
  let walk : Erdos556Splices.Simple G.Adj [a,b,c] :=
    ⟨by simp [ab.ne,ac,bc.ne],.cons ab (.cons bc (.single c))⟩
  let P := IndexedPaths.ofList [a,b,c] walk (rfl : [a,b,c].length=2+1)
  exact ⟨a,onA,c,onC,ac,2,floor,roof,⟨⟨P,rfl,rfl⟩⟩⟩

private theorem route_one {V : Type u} {G : SimpleGraph V} {T : Finset V}
    {a b : V} (onA : a∈T) (onB : b∈T) (ab : G.Adj a b)
    {lo hi : Nat} (floor : lo≤1) (roof : 1≤hi) : Routed G T lo hi := by
  classical
  let walk : Erdos556Splices.Simple G.Adj [a,b] := ⟨by simp [ab.ne],.cons ab (.single b)⟩
  let P := IndexedPaths.ofList [a,b] walk (rfl : [a,b].length=1+1)
  exact ⟨a,onA,b,onB,ab.ne,1,floor,roof,⟨⟨P,rfl,rfl⟩⟩⟩

private theorem reject_three {V : Type u} {G : SimpleGraph V} {T : Finset V}
    (absent : ¬Routed G T 3 14) {a b c d : V} (onA : a∈T) (onD : d∈T)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ac : a≠c) (ad : a≠d) (bd : b≠d) : False := by
  classical
  let walk : Erdos556Splices.Simple G.Adj [a,b,c,d] :=
    ⟨by simp [ab.ne,ac,ad,bc.ne,bd,cd.ne],.cons ab (.cons bc (.cons cd (.single d)))⟩
  let P := IndexedPaths.ofList [a,b,c,d] walk (rfl : [a,b,c,d].length=3+1)
  exact absent ⟨a,onA,d,onD,ad,3,by decide,by decide,⟨⟨P,rfl,rfl⟩⟩⟩

private theorem reject_four {V : Type u} {G : SimpleGraph V} {T : Finset V}
    (absent : ¬Routed G T 3 14) {a b c d e : V} (onA : a∈T) (onE : e∈T)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ac : a≠c) (ad : a≠d) (ae : a≠e) (bd : b≠d) (be : b≠e) (ce : c≠e) : False := by
  classical
  let walk : Erdos556Splices.Simple G.Adj [a,b,c,d,e] :=
    ⟨by simp [ab.ne,ac,ad,ae,bc.ne,bd,be,cd.ne,ce,de.ne],
      .cons ab (.cons bc (.cons cd (.cons de (.single e))))⟩
  let P := IndexedPaths.ofList [a,b,c,d,e] walk (rfl : [a,b,c,d,e].length=4+1)
  exact absent ⟨a,onA,e,onE,ae,4,by decide,by decide,⟨⟨P,rfl,rfl⟩⟩⟩

theorem two {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤TwoPathExtension.degree G.Adj x) (dense : Fintype.card V<6*(δ+1))
    (connected : G.Connected) (e : Fin 3 ↪ V) : Routed G (Finset.univ.map e) 2 14 := by
  classical
  let T := Finset.univ.map e
  have terminal (i : Fin 3) : e i∈T := Finset.mem_map_of_mem e (Finset.mem_univ i)
  by_contra absent
  have adjacent (i j : Fin 3) (ne : i≠j) : G.Adj (e i) (e j) := by
    obtain ⟨q,upper,P,first,last⟩ := C47DenseShortPath.between (k:=6) G minimum dense connected (e i) (e j)
    have diff : e i≠e j := fun equal => ne (e.injective equal)
    have qOne : q=1 := by
      by_contra other
      by_cases zero : q=0
      · subst q
        exact diff (first.symm.trans last)
      exact absent ⟨_,terminal i,_,terminal j,diff,q,by omega,by omega,⟨⟨P,first,last⟩⟩⟩
    subst q
    exact edge_of_one P first last
  exact absent (route_two (terminal 0) (terminal 2) (adjacent 0 1 (by decide))
    (adjacent 1 2 (by decide)) (fun eq => (by decide : (0 : Fin 3)≠2) (e.injective eq)) (by decide) (by decide))

theorem close_pair {V : Type u} [Fintype V] {δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤TwoPathExtension.degree G.Adj x) (dense : Fintype.card V<k*(δ+1))
    (e : Fin k ↪ V) : Routed G (Finset.univ.map e) 1 2 := by
  classical
  by_contra absent
  apply (not_le_of_gt dense) (C47DenseShortPath.packed G minimum e ?_)
  intro i j ne z one two
  have first : e i∈Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ i)
  have last : e j∈Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ j)
  have diff : e i≠e j := fun eq => ne (e.injective eq)
  rcases one with same | edge
  · rcases two with same' | edge'
    · exact diff (same.trans same'.symm)
    exact absent (route_one first last ((same ▸ edge').symm) (by decide) (by decide))
  rcases two with same | edge'
  · exact absent (route_one first last (same.symm ▸ edge) (by decide) (by decide))
  exact absent (route_two first last edge edge'.symm diff (by decide) (by decide))

private theorem star {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤TwoPathExtension.degree G.Adj x) (dense : Fintype.card V<6*(δ+1))
    (connected : G.Connected) (T : Finset V) (someTerminal : T.Nonempty) (absent : ¬Routed G T 3 14) :
    ∃ z,∀ v∈T,v≠z → G.Adj z v := by
  classical
  obtain ⟨x,xT⟩ := someTerminal
  have near (y : V) (yT : y∈T) (distinct : x≠y) : G.Adj x y ∨ ∃ z,G.Adj x z ∧ G.Adj z y := by
    obtain ⟨q,upper,P,first,last⟩ := C47DenseShortPath.between (k:=6) G minimum dense connected x y
    have positive : 1≤q := by
      by_contra! zero
      have h : q=0 := by omega
      subst q
      exact distinct (first.symm.trans last)
    have small : q≤2 := by
      by_contra! large
      exact absent ⟨x,xT,y,yT,distinct,q,large,by omega,⟨⟨P,first,last⟩⟩⟩
    have lengths : q=1 ∨ q=2 := by omega
    rcases lengths with rfl | rfl
    · exact Or.inl (edge_of_one P first last)
    exact Or.inr (common_of_two P first last)
  by_cases depthTwo : ∃ y∈T,y≠x ∧ ¬G.Adj x y
  · obtain ⟨y,yT,yx,noXY⟩ := depthTwo
    obtain ⟨z,xz,zy⟩ := (near y yT yx.symm).resolve_left noXY
    refine ⟨z,?_⟩
    intro w wT wz
    by_cases wx : w=x
    · subst w
      exact xz.symm
    by_cases wy : w=y
    · subst w
      exact zy
    rcases near w wT (fun eq=>wx eq.symm) with xw | ⟨u,xu,uw⟩
    · exact (reject_three absent wT yT xw.symm xz zy wz wy yx.symm).elim
    by_cases uz : u=z
    · rwa [uz] at uw
    have yu : y≠u := fun equal => noXY (equal.symm ▸ xu)
    exact (reject_four absent yT wT zy.symm xz.symm xu uw yx yu (fun eq=>wy eq.symm) (fun eq=>uz eq.symm) wz.symm (fun eq=>wx eq.symm)).elim
  refine ⟨x,?_⟩
  intro w wT wx
  by_contra missing
  exact depthTwo ⟨w,wT,wx,missing⟩

private theorem closed_trim {V : Type u} [Fintype V] (G : SimpleGraph V) {x z : V}
    (edge : G.Adj x z) : Fintype.card {v : V // C47DenseShortPath.closed G x v ∧ v≠z} =
      TwoPathExtension.degree G.Adj x := by
  classical
  let N := Finset.univ.filter (C47DenseShortPath.closed G x)
  have onN : z∈N := Finset.mem_filter.mpr ⟨Finset.mem_univ z,Or.inr edge⟩
  have cN : N.card=1+TwoPathExtension.degree G.Adj x := by
    rw [← Fintype.card_subtype (C47DenseShortPath.closed G x)]
    exact C47DenseShortPath.count_closed G x
  let J := N.erase z
  have eq : (Finset.univ.filter (fun v : V=>C47DenseShortPath.closed G x v ∧ v≠z))=J := by
    ext v
    simp [J,N,and_comm]
  rw [Fintype.card_subtype,eq]
  have cardJ : J.card+1=N.card := Finset.card_erase_add_one onN
  omega

theorem three {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤TwoPathExtension.degree G.Adj x) (dense : Fintype.card V<6*(δ+1))
    (small : Fintype.card V<6*δ) (connected : G.Connected) (T : Finset V)
    (terminals : 7≤T.card) : Routed G T 3 14 := by
  classical
  by_contra absent
  obtain ⟨z,hub⟩ := star G minimum dense connected T (Finset.card_pos.mp (by omega)) absent
  let L := T.erase z
  have many : 6≤L.card := by
    by_cases member : z∈T
    · have counted : L.card+1=T.card := Finset.card_erase_add_one member
      omega
    have same : L=T := Finset.erase_eq_of_notMem member
    rw [same]
    omega
  have leaf (x : V) (onX : x∈L) : x≠z ∧ x∈T := Finset.mem_erase.mp onX
  have another (x y : V) : ∃ w∈L,w≠x ∧ w≠y := by
    by_contra! missing
    have included : L⊆{x,y} := by
      intro w onW
      by_cases hit : w=x
      · simp [hit]
      have eq : w=y := missing w onW hit
      simp [eq]
    have high := Finset.card_le_card included
    have two : ({x,y} : Finset V).card≤2 := by by_cases eq : x=y <;> simp [eq]
    omega
  have independent (x y : V) (onX : x∈L) (onY : y∈L) : ¬G.Adj x y := by
    intro edge
    obtain ⟨w,onW,wx,wy⟩ := another x y
    exact reject_three absent (leaf w onW).2 (leaf y onY).2 (hub w (leaf w onW).2 (leaf w onW).1).symm
      (hub x (leaf x onX).2 (leaf x onX).1) edge wx wy (leaf y onY).1.symm
  have disjoint (x y v : V) (onX : x∈L) (onY : y∈L) (xy : x≠y)
      (xv : C47DenseShortPath.closed G x v ∧ v≠z) (yv : C47DenseShortPath.closed G y v ∧ v≠z) : False := by
    obtain ⟨left,nz⟩ := xv
    obtain ⟨right,_⟩ := yv
    rcases left with rfl | edgeX
    · rcases right with equal | edgeY
      · exact xy equal.symm
      exact independent y x onY onX edgeY
    rcases right with rfl | edgeY
    · exact independent x y onX onY edgeX
    obtain ⟨w,onW,wx,wy⟩ := another x y
    have wv : w≠v := fun equal => independent x w onX onW (equal.symm ▸ edgeX)
    exact reject_four absent (leaf w onW).2 (leaf y onY).2 (hub w (leaf w onW).2 (leaf w onW).1).symm
      (hub x (leaf x onX).2 (leaf x onX).1) edgeX edgeY.symm wx wv wy nz.symm (leaf y onY).1.symm xy
  let S := Σ x : ↥L, {v : V // C47DenseShortPath.closed G x.val v ∧ v≠z}
  let f : S → V := fun pair=>pair.2.val
  have once : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    change a.val=b.val at eq
    by_cases same : x=y
    · subst y
      have equal : a=b := Subtype.ext eq
      cases equal
      rfl
    have different : x.val≠y.val := fun h=>same (Subtype.ext h)
    exact (disjoint x.val y.val a.val x.property y.property different a.property (eq.symm ▸ b.property)).elim
  have lower : L.card*δ ≤ Fintype.card S := by
    rw [Fintype.card_sigma]
    calc
      L.card*δ = ∑ _ : ↥L,δ := by simp
      _ ≤ ∑ x : ↥L,Fintype.card {v : V // C47DenseShortPath.closed G x.val v ∧ v≠z} := by
        apply Finset.sum_le_sum
        intro x _
        rw [closed_trim G (hub x.val (leaf x.val x.property).2 (leaf x.val x.property).1).symm]
        exact minimum x.val
  have bound := Nat.mul_le_mul_right δ many
  exact (not_le_of_gt small) (bound.trans (lower.trans (Fintype.card_le_of_injective f once)))

#print axioms two
#print axioms close_pair
#print axioms three
end Erdos556External.C43TerminalRoute
