module
import all C7OuterLedger
namespace Erdos556External.C7NineBasic
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterLedger
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 26000
open scoped Classical BigOperators

abbrev Set25 := Finset (Fin 25)
abbrev Clique (G : Graph 25) (K : Set25) := ∀ x∈K,∀ y∈K,x≠y→G.Adj x y

variable {G : Graph 25} {K L R H J : Set25} {x y z : Fin 25}
theorem one (G : Graph 25) (x : Fin 25) : edges G {x}=0 := by
  apply stable_zero
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]
  exact G.loopless _

theorem add {x : Fin 25} (G : Graph 25) (h : x∉K) :
    edges G (insert x K)=edges G K+(contacts G K x).card := by
  have dis : Disjoint ({x} : Set25) K := Finset.disjoint_singleton_left.mpr h
  have step := join G dis
  simpa only [Finset.singleton_union,one,Nat.zero_add,Finset.sum_singleton] using step

private theorem unit (n : Nat) : n.choose 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ,ih];simp [Nat.add_comm]

theorem count (clique : Clique G K) : edges G K=K.card.choose 2 := by
  induction K using Finset.induction_on with
  | empty => simp [edges];rfl
  | @insert x S hx ih =>
    have sub : S ⊆ insert x S := Finset.subset_insert _ _
    have smaller : Clique G S := fun u hu v hv=>clique _ (sub hu) _ (sub hv)
    have all : contacts G S x=S := by
      ext y
      rw [member]
      exact ⟨And.left,fun hy=>⟨hy,clique _ (Finset.mem_insert_self _ _) _ (sub hy)
        (fun e=>hx (e.symm ▸ hy))⟩⟩
    rw [add G hx,ih smaller,all,Finset.card_insert_of_notMem hx,Nat.choose_succ_succ,unit,
      Nat.add_comm]

theorem three (xy : x≠y) (xz : x≠z) (yz : y≠z) : ({x,y,z} : Set25).card=3 := by
  simp [xy,xz,yz]

theorem large (K : Set25) (n : Nat) (h : n≤K.card) (D : Set25) (d : D.card<n) :
    ∃ x,x∈K ∧ x∉D := fresh (d.trans_le h)

theorem insertStable (sa : Stable G R) (apart : ∀ r∈R,¬G.Adj x r) : Stable G (insert x R) := by
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl|h <;> rcases Finset.mem_insert.mp hb with rfl|k
  · exact G.loopless _
  · exact apart _ k
  · exact fun e=>apart _ h (G.symmetric e)
  exact sa _ h _ k

theorem makeTen (ng : NoGift G) (size : R.card=9) (sa : Stable G R)
    (outside : x∉R) (apart : ∀ r∈R,¬G.Adj x r)
    (I : Set25) (amount : I.card=3) (sep : ∀ y∈I,y∉R ∧ x≠y)
    (thin : ∀ y∈I,(contacts G (insert x R) y).card≤1)
    (left : ∃ a∈I,¬G.Adj x a) (right : ∃ a∈I,∀ r∈R,¬G.Adj a r) : False := by
  have dis : Disjoint (insert x R) I := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨p,q⟩ := sep _ h
    rcases Finset.mem_insert.mp hy with eq|mem
    · exact q eq.symm
    exact p mem
  have enough : 10≤(insert x R).card := by rw [Finset.card_insert_of_notMem outside,size]
  apply ng _ _ enough amount dis (insertStable sa apart) thin
  intro z hz all
  rcases Finset.mem_insert.mp hz with rfl|h
  · obtain ⟨a,ha,ne⟩ := left
    exact (ne (all _ ha)).elim
  obtain ⟨a,ha,ne⟩ := right
  exact (ne _ h (G.symmetric (all _ ha))).elim

theorem weak_on_insert (x : Fin 25) (clear : ∀ r∈R,¬G.Adj y r) :
    (contacts G (insert x R) y).card≤1 := by
  have sub : contacts G (insert x R) y ⊆ {x} := by
    intro r hr
    obtain ⟨mem,e⟩ := member.mp hr
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp mem).resolve_right (fun m=>clear _ m e))
  simpa using Finset.card_le_card sub

theorem forceClique (ng : NoGift G) (size : R.card=9) (sa : Stable G R)
    (sep : ∀ x∈K,x∉R) (off : ∀ x∈K,∀ r∈R,¬G.Adj x r) (room : 4≤K.card) : Clique G K := by
  intro x hx y hy xy
  by_contra miss
  obtain ⟨u,hu,nu⟩ := large K 4 room {x,y} (by have:=card_pair x y;omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nu
  obtain ⟨v,hv,nv⟩ := large K 4 room {x,y,u} (by rw [three xy (fun e=>nu.1 e.symm) (fun e=>nu.2 e.symm)];decide)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nv
  let I : Set25 := {y,u,v}
  have inc : I ⊆ K := by
    intro a ha
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have xn : x∉I := by
    simp only [I,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨xy,fun e=>nu.1 e.symm,fun e=>nv.1 e.symm⟩
  have my : y∈I := Finset.mem_insert_self _ _
  exact makeTen ng size sa (sep _ hx) (off _ hx) I
    (three (fun e=>nu.2 e.symm) (fun e=>nv.2.1 e.symm) (fun e=>nv.2.2 e.symm))
    (fun _ h=>⟨sep _ (inc h),fun e=>xn (e.symm ▸ h)⟩)
    (fun _ h=>weak_on_insert _ (off _ (inc h))) ⟨y,my,miss⟩ ⟨y,my,off _ hy⟩

#print axioms forceClique
#print axioms count
end Erdos556External.C7NineBasic
