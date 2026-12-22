module
import all C13CliqueSevenCorePeel
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. A bipartite cut of minimum degree
three with no marked six-edge path has complete components on three marked vertices. -/
namespace Erdos556External.C13CliqueSevenBipartiteCore

open RamseyC12 C13CliqueTenRowLedger C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def Free {n : Nat} (G : Graph n) (H A : Finset (Fin n)) : Prop :=
  ∀ x∈H,∀ y∈H,¬Nonempty (On (relation G) 6 x y (↑(H∪A) : Set (Fin n)))

private theorem sequence_injective {n : Nat} (a x b y c z d : Fin n)
    (once : [a,x,b,y,c,z,d].Nodup) :
    Function.Injective (![a,x,b,y,c,z,d] : Fin 7→Fin n) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at once
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

private theorem forced {n : Nat} {G : Graph n} {H L : Finset (Fin n)} (free : Free G H L)
    (disjoint : Disjoint H L) {a b c x y z : Fin n}
    (aH : a∈H) (bH : b∈H) (cH : c∈H)
    (xL : x∈L) (yL : y∈L) (zL : z∈L)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ax : G.adj a x=true) (bx : G.adj b x=true) (by_ : G.adj b y=true)
    (cy : G.adj c y=true) (cz : G.adj c z=true) :
    row G H z⊆{a,b,c} := by
  classical
  intro d inRow
  obtain ⟨dH,zd⟩ := Finset.mem_filter.mp inRow
  by_contra missing
  have da : d≠a := fun eq=>missing (by simp [eq])
  have db : d≠b := fun eq=>missing (by simp [eq])
  have dc : d≠c := fun eq=>missing (by simp [eq])
  have across {u v : Fin n} (uh : u∈H) (vl : v∈L) : u≠v :=
    fun eq=>Finset.disjoint_left.mp disjoint uh (eq.symm ▸ vl)
  have once : [a,x,b,y,c,z,d].Nodup := by
    simp [List.nodup_cons,ab,ac,bc,da.symm,db.symm,dc.symm,xy,xz,yz,
      across aH xL,across aH yL,across aH zL,across bH xL,across bH yL,across bH zL,
      across cH xL,across cH yL,across cH zL,across dH xL,across dH yL,across dH zL,
      (across bH xL).symm,(across cH xL).symm,(across cH yL).symm,(across dH xL).symm,
      (across dH yL).symm,(across dH zL).symm]
  let word : Fin 7→Fin n := ![a,x,b,y,c,z,d]
  let path : (relation G).SimplePath 6 a d := ⟨word,sequence_injective _ _ _ _ _ _ _ once,rfl,rfl,by
    intro i
    fin_cases i
    · exact ax
    · exact (G.symm _ _).trans bx
    · exact by_
    · exact (G.symm _ _).trans cy
    · exact cz
    exact zd⟩
  apply free a aH d dH
  refine ⟨⟨path,?_⟩⟩
  intro i
  change word i∈(↑(H∪L) : Set (Fin n))
  apply Finset.mem_coe.mpr
  fin_cases i <;> simp [word,aH,bH,cH,dH,xL,yL,zL]

structure CompleteComponent {n : Nat} (G : Graph n) (H L : Finset (Fin n)) (a : Fin n) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  left_sub : left⊆H
  right_sub : right⊆L
  anchor : a∈left
  left_size : left.card=3
  right_size : 3≤right.card
  left_rows : ∀ u∈left,row G L u=right
  right_rows : ∀ v∈right,row G H v=left

theorem component {n : Nat} (G : Graph n) (H L : Finset (Fin n)) (disjoint : Disjoint H L)
    (free : Free G H L)
    (dl : ∀ x∈H,3≤(row G L x).card) (dr : ∀ x∈L,3≤(row G H x).card)
    (a : Fin n) (aH : a∈H) :
    Nonempty (CompleteComponent G H L a) := by
  classical
  have choose (S : Finset (Fin n)) (a : Fin n) (avoid : Finset (Fin n))
      (more : avoid.card < (row G S a).card) :
      ∃ x∈S,G.adj a x=true ∧ x∉avoid := by
    obtain ⟨x,mem,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card more
    exact ⟨x,(Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2,fresh⟩
  obtain ⟨x,xL,ax,_⟩ := choose L a ∅ (by simp only [Finset.card_empty];have := dl a aH;omega)
  obtain ⟨b,bH,xb,ba⟩ := choose H x {a} (by have := dr x xL;simp;omega)
  obtain ⟨y,yL,by_,yx⟩ := choose L b {x} (by have := dl b bH;simp;omega)
  obtain ⟨c,cH,yc,cFresh⟩ := choose H y {a,b} (by
    have degree := dr y yL
    have two := Finset.card_insert_le a ({b} : Finset (Fin n))
    rw [Finset.card_singleton] at two
    omega)
  obtain ⟨z,zL,cz,zFresh⟩ := choose L c {x,y} (by
    have degree := dl c cH
    have two := Finset.card_insert_le x ({y} : Finset (Fin n))
    rw [Finset.card_singleton] at two
    omega)
  have ba : b≠a := by simpa using ba
  have yx : y≠x := by simpa using yx
  have ca : c≠a := fun eq=>cFresh (by simp [eq])
  have cb : c≠b := fun eq=>cFresh (by simp [eq])
  have zx : z≠x := fun eq=>zFresh (by simp [eq])
  have zy : z≠y := fun eq=>zFresh (by simp [eq])
  have bx := (G.symm _ _).trans xb
  have cy := (G.symm _ _).trans yc
  let D : Finset (Fin n) := {a,b,c}
  let B := row G L a
  have dCount : D.card=3 := by
    have aNot : a∉({b,c} : Finset (Fin n)) := by simp [ba.symm,ca.symm]
    have bNot : b∉({c} : Finset (Fin n)) := by simp [cb.symm]
    change ({a,b,c} : Finset (Fin n)).card=3
    rw [Finset.card_insert_of_notMem aNot,Finset.card_insert_of_notMem bNot,Finset.card_singleton]
  have rightExact (v : Fin n) (vL : v∈L) (inside : row G H v⊆D) : row G H v=D :=
    Finset.eq_of_subset_of_card_le inside (by rw [dCount];exact dr v vL)
  have zExact := rightExact z zL
    (forced free disjoint aH bH cH xL yL zL ba.symm ca.symm cb.symm yx.symm zx.symm zy.symm ax bx by_ cy cz)
  have zAdj (u : Fin n) (uD : u∈D) : G.adj u z=true := by
    have present : u∈row G H z := zExact.symm ▸ uD
    exact (G.symm u z).trans ((Finset.mem_filter.mp present).2)
  have xExact := rightExact x xL (by
    have sub := forced free disjoint cH bH aH yL zL xL cb ca ba zy.symm yx zx cy by_
      (zAdj b (by simp [D])) (zAdj a (by simp [D])) ax
    intro q h
    have belongs := sub h
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at belongs ⊢
    tauto)
  have yExact := rightExact y yL
    (forced free disjoint aH bH cH xL zL yL ba.symm ca.symm cb.symm zx.symm yx.symm zy ax bx
      (zAdj b (by simp [D])) (zAdj c (by simp [D])) cy)
  have xAdj (u : Fin n) (uD : u∈D) : G.adj u x=true := by
    have present : u∈row G H x := xExact.symm ▸ uD
    exact (G.symm u x).trans ((Finset.mem_filter.mp present).2)
  have yAdj (u : Fin n) (uD : u∈D) : G.adj u y=true := by
    have present : u∈row G H y := yExact.symm ▸ uD
    exact (G.symm u y).trans ((Finset.mem_filter.mp present).2)
  have complete (u v : Fin n) (uD : u∈D) (vL : v∈L) (edge : G.adj u v=true) : row G H v=D := by
    by_cases near : v=x ∨ v=y ∨ v=z
    · rcases near with rfl|rfl|rfl
      · exact xExact
      · exact yExact
      exact zExact
    have vx : v≠x := fun h=>near (Or.inl h)
    have vy : v≠y := fun h=>near (Or.inr (Or.inl h))
    apply rightExact v vL
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at uD
    rcases uD with eq|eq|eq
    · have av : G.adj a v=true := by simpa only [eq] using edge
      have sub := forced free disjoint cH bH aH xL yL vL cb ca ba yx.symm vx.symm vy.symm
        (xAdj c (by simp [D])) bx by_ (yAdj a (by simp [D])) av
      intro q h
      have belongs := sub h
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at belongs ⊢
      tauto
    · have bv : G.adj b v=true := by simpa only [eq] using edge
      have sub := forced free disjoint aH cH bH xL yL vL ca.symm ba.symm cb yx.symm vx.symm vy.symm
        ax (xAdj c (by simp [D])) cy by_ bv
      intro q h
      have belongs := sub h
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at belongs ⊢
      tauto
    have cv : G.adj c v=true := by simpa only [eq] using edge
    exact forced free disjoint aH bH cH xL yL vL ba.symm ca.symm cb.symm yx.symm vx.symm vy.symm
      ax bx by_ cy cv
  have insideD : D⊆H := by
    intro v hv
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have leftRows (u : Fin n) (uD : u∈D) : row G L u=B := by
    ext v
    constructor
    · intro has
      obtain ⟨vL,edge⟩ := Finset.mem_filter.mp has
      have exactRow := complete u v uD vL edge
      have aa : a∈D := by simp [D]
      have present : a∈row G H v := exactRow.symm ▸ aa
      have adj := (Finset.mem_filter.mp present).2
      exact Finset.mem_filter.mpr ⟨vL,(G.symm _ _).trans adj⟩
    intro has
    obtain ⟨vL,edge⟩ := Finset.mem_filter.mp has
    have exactRow := complete a v (by simp [D]) vL edge
    have present : u∈row G H v := exactRow.symm ▸ uD
    have adj := (Finset.mem_filter.mp present).2
    exact Finset.mem_filter.mpr ⟨vL,(G.symm _ _).trans adj⟩
  have rightRows (v : Fin n) (vB : v∈B) : row G H v=D := by
    obtain ⟨vL,edge⟩ := Finset.mem_filter.mp vB
    exact complete a v (by simp [D]) vL edge
  exact ⟨⟨D,B,insideD,Finset.filter_subset _ _,by simp [D],dCount,dl a aH,leftRows,rightRows⟩⟩

theorem free_mono {n : Nat} {G : Graph n} {H A H' A' : Finset (Fin n)}
    (free : Free G H A) (left : H'⊆H) (right : A'⊆A) : Free G H' A' := by
  rintro x hx y hy ⟨path⟩
  refine free x (left hx) y (left hy) ⟨⟨path.path,?_⟩⟩
  intro i
  exact Finset.union_subset_union left right (path.contained i)

theorem asymmetric {n : Nat} (G : Graph n) (H A : Finset (Fin n))
    (outside : Disjoint H A) (free : Free G H A) :
    C13PartitionEdgeLedger.directed G H A≤2*H.card+3*A.card := by
  classical
  obtain ⟨remain⟩ := C13CliqueSevenCorePeel.peel G 2 3 H A
  have noLeft : remain.left=∅ := by
    by_contra! non
    obtain ⟨v,hv⟩ := non
    obtain ⟨piece⟩ := component G remain.left remain.right
      (outside.mono remain.left_sub remain.right_sub) (free_mono free remain.left_sub remain.right_sub)
      remain.liveLeft (fun z hz=>(show 3≤4 by decide).trans (remain.liveRight z hz)) v hv
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<piece.right.card from (by have := piece.right_size;omega))
    have many := remain.liveRight z (piece.right_sub hz)
    rw [piece.right_rows z hz,piece.left_size] at many
    omega
  have bill := remain.bill
  have zero : C13PartitionEdgeLedger.directed G remain.left remain.right=0 := by
    rw [noLeft]
    simp [C13PartitionEdgeLedger.directed]
  rw [zero,noLeft,Finset.card_empty,Nat.mul_zero] at bill
  omega

#print axioms component
#print axioms asymmetric
end Erdos556External.C13CliqueSevenBipartiteCore
