module
import all Erdos556External.ShortRemainderDense
import all Erdos556External.UniformAlternating
import all Erdos556External.ActualBipartiteLayers

/-! Christian Hissibini, private. A dense remainder provides physical
paths outside the two shores. The three ways to attach them to the
prescribed cut paths force the attached exterior vertices to be independent. -/
namespace Erdos556External.ShortRemainderAttachments

open Erdos556 RamseyC9 LayerRoutes BipartiteLayerTransport Erdos556.OddWindows
set_option autoImplicit false

theorem physical_ore {N m : Nat} (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (length : xs.length=2*m)
    (large : 2≤m)
    (rows : ∀ a∈xs,∀ b∈xs,a≠b →
      2*m+1≤(colourGraph colour symmetric c).degreeIn xs a+
        (colourGraph colour symmetric c).degreeIn xs b) :
    ∀ x∈xs,∀ y∈xs,x≠y →
      Nonempty (Route (fun a b => colour a b=c) xs (2*m-1) x y) ∧
        ∃ z∈xs,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y := by
  classical
  let V := {v : Fin N // v∈xs}
  obtain ⟨size,ore⟩ := ShortRemainderDense.paths_and_common
    (colourGraph colour symmetric c) xs distinct length rows large
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order xs distinct).trans length
  intro x hx y hy different
  let a : V := ⟨x,hx⟩
  let b : V := ⟨y,hy⟩
  obtain ⟨⟨P⟩,z,xa,ya⟩ := ore a b (fun same => different (congrArg Subtype.val same))
  let label : Fin ((2*m-1)+1) → Fin (Fintype.card V) := fun i => ⟨i.val,by have := i.isLt;omega⟩
  have injective : Function.Injective label :=
    fun _ _ same => Fin.ext (congrArg (fun k : Fin (Fintype.card V) => k.val) same)
  refine ⟨⟨{
    path := {
      vertex := fun i => (P.vertex (label i)).val
      injective := fun _ _ same => injective (P.vertex.injective (Subtype.ext same))
      step := by
        intro i
        have bound : i.val<2*m-1 := i.isLt
        let next : Fin ((2*m-1)+1) := ⟨i.val+1,Nat.succ_lt_succ bound⟩
        exact (P.edge i.val (label next).isLt).2 }
    starts := congrArg Subtype.val P.starts
    ends := by
      change (P.vertex (label ⟨2*m-1,by omega⟩)).val=y
      have lastLabel : label ⟨2*m-1,by omega⟩=⟨Fintype.card V-1,by omega⟩ := by
        apply Fin.ext
        change 2*m-1=Fintype.card V-1
        omega
      rw [lastLabel]
      exact congrArg Subtype.val P.ends
    inside := fun i => (P.vertex (label i)).property }⟩,
    z.val,z.property,xa.2,ya.2,xa.1.symm,ya.1.symm⟩

private def toGraphPath {N q : Nat} {colour : Erdos556.EdgeColouring N}
    {symmetric : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {pool : List (Fin N)} {x y : Fin N}
    (route : Route (fun a b => colour a b=c) pool q x y) :
    (colourGraph colour symmetric c).SimplePath q x y where
  vertex := route.path.vertex
  injective := route.path.injective
  first := route.starts
  last := route.ends
  consecutive := fun i => ⟨fun collision => by
    have places := congrArg Fin.val (route.path.injective collision)
    change i.val=i.val+1 at places
    omega,route.path.step ⟨i.val,by have := i.isLt;omega⟩⟩

private theorem across_shores {N n p q : Nat} {colour : Erdos556.EdgeColouring N}
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    {inside outside : List (Fin N)} {a b x y : Fin N}
    (P : Route (fun u v => colour u v=c) inside p a b)
    (Q : Route (fun u v => colour u v=c) outside q y x)
    (leftIn : a∈inside) (rightIn : b∈inside) (different : a≠b)
    (apart : ∀ v∈outside,v∉inside) (xa : colour x a=c) (yb : colour y b=c)
    (positive : 0<p) (total : p+(q+2)=n) : MonochromaticCycle n colour := by
  obtain ⟨returnPath⟩ := attach_two_ends Q b a (fun hx=>apart b hx rightIn) (fun hx=>apart a hx leftIn)
    different.symm ((sym _ _).trans yb) xa
  let G := colourGraph colour sym c
  let left := toGraphPath (symmetric := sym) P
  let right := toGraphPath (symmetric := sym) returnPath
  have separated : ∀ i j,i.val<p → j.val<q+2 → left.vertex i≠right.vertex j := by
    intro i j beforeI beforeJ collision
    have belongs : right.vertex j∈b::a::outside := returnPath.inside j
    rcases List.mem_cons.mp belongs with atB | tail
    · have ending := left.injective (collision.trans (atB.trans left.last.symm))
      have eq := congrArg Fin.val ending
      change i.val=p at eq
      omega
    rcases List.mem_cons.mp tail with atA | outer
    · have ending := right.injective (atA.trans right.last.symm)
      have eq := congrArg Fin.val ending
      change j.val=q+2 at eq
      omega
    have leftMember := P.inside i
    rw [show P.path.vertex i=right.vertex j from collision] at leftMember
    exact apart (right.vertex j) outer leftMember
  have cycle := G.cycle_of_two_paths left right positive (by omega) separated
  rw [total] at cycle
  obtain ⟨labels,injective,edges⟩ := cycle
  exact ⟨labels,injective,c,fun j => (edges j).2⟩

private theorem common_anchor {N m : Nat} {colour : Erdos556.EdgeColouring N} {c : Fin 3}
    {xs : List (Fin N)} {a x y : Fin N}
    (large : 2≤m) (Q : Route (fun u v => colour u v=c) xs (2*m-1) y x)
    (fresh : a∉xs) (ay : colour a y=c) (xa : colour x a=c) :
    MonochromaticCycle (2*m+1) colour := by
  let P := Q.prepend a fresh ay
  have exactLength : (2*m-1)+1+1=2*m+1 := by omega
  have result := UniformAlternating.close_simple_path colour c (by omega) P.path (by
    have ending : P.path.vertex ⟨(2*m-1)+1,by omega⟩=x := P.ends
    have start : P.path.vertex ⟨0,by omega⟩=a := P.starts
    have index : (⟨((2*m-1)+1+1)-1,by omega⟩ : Fin ((2*m-1)+1+1))=⟨(2*m-1)+1,by omega⟩ :=
      Fin.ext (by change (2*m-1+1+1)-1=2*m-1+1;omega)
    rw [index,ending,start]
    exact xa)
  simpa only [exactLength] using result

private theorem single_edge {V : Type} {edge : V→V→Prop} {xs : List V} {x y : V}
    (hx : x∈xs) (hy : y∈xs) (different : x≠y) (xy : edge x y) :
    Nonempty (Route edge xs 1 x y) := by
  let L := [x,y]
  let rule : Erdos556Splices.Simple edge L := ⟨by simp [L,different],.cons xy (.single _)⟩
  let P := IndexedPaths.ofList L rule (g := 2) rfl
  exact ⟨⟨P,rfl,rfl,fun i => by
    have pos := i.isLt
    have options : i.val=0 ∨ i.val=1 := by omega
    rcases options with zero | one
    · rw [show i=⟨0,by decide⟩ from Fin.ext zero];change x∈xs;exact hx
    · rw [show i=⟨1,by decide⟩ from Fin.ext one];change y∈xs;exact hy⟩⟩

private theorem two_edges {V : Type} {edge : V→V→Prop} {xs : List V} {x w y : V}
    (hx : x∈xs) (hw : w∈xs) (hy : y∈xs)
    (xw : x≠w) (xy : x≠y) (wy : w≠y) (first : edge x w) (last : edge w y) :
    Nonempty (Route edge xs 2 x y) := by
  let L := [x,w,y]
  let rule : Erdos556Splices.Simple edge L := ⟨by simp [L,xw,xy,wy],.cons first (.cons last (.single _))⟩
  let P := IndexedPaths.ofList L rule (g := 3) rfl
  exact ⟨⟨P,rfl,rfl,fun i => by
    have pos := i.isLt
    have options : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases options with zero | one | two
    · rw [show i=⟨0,by decide⟩ from Fin.ext zero];change x∈xs;exact hx
    · rw [show i=⟨1,by decide⟩ from Fin.ext one];change w∈xs;exact hw
    · rw [show i=⟨2,by decide⟩ from Fin.ext two];change y∈xs;exact hy⟩⟩

theorem independent_attached {N m cutoff : Nat} (large : 6≤m)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (sides : Bool→List (Fin N)) (rest : List (Fin N))
    (apart : ∀ v∈rest,v∉pool sides)
    (paths : ExactPaths (fun u v => colour u v=c) sides cutoff (2*m-1)) (room : cutoff≤2*m-3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (ore : ∀ x∈rest,∀ y∈rest,x≠y →
      Nonempty (Route (fun a b => colour a b=c) rest (2*m-1) x y) ∧
        ∃ z∈rest,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y) :
    ∀ x∈rest,∀ y∈rest,x≠y →
      (∃ i a,a∈sides i ∧ colour x a=c) →
      (∃ j b,b∈sides j ∧ colour y b=c) →
      colour x y≠c := by
  intro x hx y hy xy first last col
  obtain ⟨i,a,ai,xa⟩ := first
  obtain ⟨j,b,bj,yb⟩ := last
  have inPool (k : Bool) (v : Fin N) (member : v∈sides k) : v∈pool sides := by
    cases k
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have aInside := inPool i a ai
  have bInside := inPool j b bj
  obtain ⟨⟨Q⟩,z,hz,yToZ,xToZ,zNeY,zNeX⟩ := ore y hy x hx xy.symm
  by_cases same : a=b
  · subst b
    exact absence (common_anchor (by omega : 2≤m) Q (fun member => apart a member aInside)
      ((sym _ _).trans yb) xa)
  by_cases equalSide : i=j
  · obtain ⟨P⟩ := paths i j a ai b bj same (2*m-2) (by omega) (by omega)
      (by simp only [parity,equalSide,if_true];omega)
    obtain ⟨short⟩ := single_edge (edge := fun u v => colour u v=c) hy hx xy.symm ((sym _ _).trans col)
    exact absence (across_shores sym c P short aInside bInside same apart xa yb (by omega) (by omega))
  obtain ⟨P⟩ := paths i j a ai b bj same (2*m-3) room (by omega)
    (by simp only [parity,if_neg equalSide];omega)
  obtain ⟨short⟩ := two_edges (edge := fun u v => colour u v=c) hy hz hx zNeY.symm xy.symm zNeX yToZ ((sym _ _).trans xToZ)
  exact absence (across_shores sym c P short aInside bInside same apart xa yb (by omega) (by omega))

#print axioms physical_ore
#print axioms independent_attached

end Erdos556External.ShortRemainderAttachments
