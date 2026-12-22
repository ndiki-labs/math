module
import all C8DenseCoreReduction
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. The equality case at order twenty,
using strict-quarter interpolation after removal of a vertex or a triangle. -/
namespace Erdos556External.C8OrderTwenty
open RamseyC9 ExteriorBlockReduction
open scoped Classical
set_option autoImplicit false

private theorem row_sum_ge {T : Type} (xs : List T) (f : T → Nat) (floor : Nat)
    (lower : ∀ x∈xs,floor≤f x) : xs.length*floor≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have tail := ih (fun x hit=>lower x (List.mem_cons_of_mem _ hit))
    have head := lower v (by simp)
    simp [Nat.add_mul]
    omega

private theorem contains_of_family {n : Nat} (G : Graph n) (xs : List (Fin n)) (distinct : xs.Nodup)
    (large : 4*(xs.length-1)<G.edgeCountIn xs)
    (quarter : xs.length*xs.length<4*G.edgeCountIn xs) : ContainsExact G 8 := by
  let label (i : Fin xs.length) : Fin n := xs[i.val]
  have once : Function.Injective label := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  let H := G.induced label
  have listed : (List.finRange xs.length).map label=xs := by
    apply List.ext_getElem
    · simp
    intro i left right
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have records : H.edgeCount=G.edgeCountIn xs := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
  exact exact_cycle_of_induced G label once
    (C8StrictQuarterCore.contains_of_dense H (by rwa [records]) (by rwa [records]))

private theorem degree_erase_adj {n : Nat} (G : Graph n) {xs : List (Fin n)} {a v : Fin n}
    (member : a∈xs) (edge : G.Adj v a) :
    G.degreeIn xs v=G.degreeIn (xs.erase a) v+1 := by
  have count := (List.perm_cons_erase member).countP_eq (fun x=>decide (G.Adj v x))
  simpa only [Graph.degreeIn,List.countP_cons,decide_eq_true edge,ite_true] using count

private def slots (i : Fin 8) : Fin 4 ⊕ Fin 4 :=
  let k : Fin 4 := ⟨i.val/2,by have h:=i.isLt;omega⟩
  if i.val%2=0 then .inl k else .inr k

private theorem follows (i : Fin 8) :
    (∃ a b,slots i=Sum.inl a ∧ slots (Erdos556.next i)=Sum.inr b) ∨
    (∃ a b,slots i=Sum.inr b ∧ slots (Erdos556.next i)=Sum.inl a) := by
  fin_cases i <;> first
  | exact Or.inl ⟨_,_,rfl,rfl⟩
  | exact Or.inr ⟨_,_,rfl,rfl⟩

private theorem slot_once : ∀ i j : Fin 8,slots i=slots j → i=j := by decide +kernel

private theorem four_by_four {n : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (left : 4≤X.card) (right : 4≤Y.card) (apart : Disjoint X Y)
    (complete : ∀ x∈X,∀ y∈Y,G.Adj x y) : ContainsExact G 8 := by
  obtain ⟨A⟩ : Nonempty (Fin 4 ↪ ↥X) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using left)
  obtain ⟨B⟩ : Nonempty (Fin 4 ↪ ↥Y) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using right)
  let label : Fin 4 ⊕ Fin 4 → Fin n := Sum.elim (fun i=>(A i).val) (fun i=>(B i).val)
  have once : Function.Injective label := by
    intro i j same
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (A.injective (Subtype.ext same))
    · change (A i).val=(B j).val at same
      exact (Finset.disjoint_left.mp apart (A i).property (by rw [same];exact (B j).property)).elim
    · change (B i).val=(A j).val at same
      exact (Finset.disjoint_left.mp apart (A j).property (by rw [←same];exact (B i).property)).elim
    exact congrArg Sum.inr (B.injective (Subtype.ext same))
  refine ⟨label ∘ slots,once.comp (fun i j same=>slot_once i j same),?_⟩
  intro i
  change G.Adj (label (slots i)) (label (slots (Erdos556.next i)))
  rcases follows i with ⟨a,b,start,finish⟩|⟨a,b,start,finish⟩ <;> rw [start,finish]
  · exact complete _ (A a).property _ (B b).property
  exact G.symmetric (complete _ (A a).property _ (B b).property)

private theorem triangle_free_regular (G : Graph 20)
    (regular : ∀ x,G.degreeIn (List.finRange 20) x=10)
    (noTriangle : ¬∃ a b c,G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) : ContainsExact G 8 := by
  classical
  let N (x : Fin 20) : Finset (Fin 20) := Finset.univ.filter (G.Adj x)
  have degree (x : Fin 20) : (N x).card=10 := by
    let xs := List.finRange 20
    let p : Fin 20 → Bool := fun y=>decide (G.Adj x y)
    have same : (xs.filter p).toFinset=N x := by
      rw [List.toFinset_filter]
      ext y
      simp [xs,p,N]
    rw [←same,List.toFinset_card_of_nodup ((List.nodup_finRange 20).filter p)]
    have pay := List.countP_eq_length_filter (p:=p) (l:=xs)
    rw [←pay]
    exact regular x
  have hasNeighbor : ∃ b : Fin 20,G.Adj 0 b := by
    obtain ⟨b,h⟩ := Finset.card_pos.mp (show 0<(N 0).card by rw [degree];decide)
    exact ⟨b,(Finset.mem_filter.mp h).2⟩
  obtain ⟨b,ab⟩ := hasNeighbor
  let A := N 0
  let B := N b
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ax bx
    exact noTriangle ⟨0,b,x,ab,(Finset.mem_filter.mp bx).2,
      G.symmetric (Finset.mem_filter.mp ax).2⟩
  have full : A∪B=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint disjoint,Fintype.card_fin]
    exact congrArg₂ (·+·) (degree 0) (degree b)
  have complete (x : Fin 20) (left : x∈A) : N x=B := by
    apply Finset.eq_of_subset_of_card_le _ (by change (N b).card≤(N x).card;rw [degree,degree])
    intro y adj
    have either : y∈A∪B := full.symm ▸ Finset.mem_univ y
    rcases Finset.mem_union.mp either with bad|right
    · exact (noTriangle ⟨0,x,y,(Finset.mem_filter.mp left).2,(Finset.mem_filter.mp adj).2,
        G.symmetric (Finset.mem_filter.mp bad).2⟩).elim
    exact right
  exact four_by_four G A B (by rw [degree];decide) (by rw [degree];decide) disjoint
    (fun x left y right=>(Finset.mem_filter.mp ((complete x left).symm ▸ right)).2)

theorem contains {G : Graph 20} (density : 100≤G.edgeCount) : ContainsExact G 8 := by
  classical
  by_cases extra : 100<G.edgeCount
  · exact C8StrictQuarterCore.contains_of_dense G (by omega) (by omega)
  have exactCount : G.edgeCount=100 := by omega
  let all := List.finRange 20
  let d := G.degreeIn all
  have counts : G.edgeCountIn all=100 := by rw [Graph.edgeCountIn_finRange,exactCount]
  by_cases low : ∃ x : Fin 20,d x≤9
  · obtain ⟨x,degree⟩ := low
    change G.degreeIn all x≤9 at degree
    have member : x∈all := List.mem_finRange _
    have left := G.edgeCountIn_erase member
    have size : (all.erase x).length=19 := by rw [List.length_erase_of_mem member,List.length_finRange]
    exact contains_of_family G (all.erase x) ((List.nodup_finRange 20).erase x) (by rw [size];omega)
      (by rw [size];omega)
  have bounded (x : Fin 20) : 10≤d x := by by_contra! h; exact low ⟨x,by omega⟩
  have regular (x : Fin 20) : d x=10 := by
    have sum := G.degree_sum all
    rw [counts] at sum
    have member : x∈all := List.mem_finRange _
    have left := List.sum_map_erase d member
    have size : (all.erase x).length=19 := by rw [List.length_erase_of_mem member,List.length_finRange]
    have pay := row_sum_ge (all.erase x) d 10 (fun y _=>bounded y)
    rw [size] at pay
    change (all.map d).sum=200 at sum
    have lower := bounded x
    omega
  by_cases triangle : ∃ a b c,G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a,b,c,ab,bc,ca⟩ := triangle
    have ne {x y : Fin 20} (edge : G.Adj x y) : x≠y := fun eq=>G.loopless x (eq ▸ edge)
    have ba := G.symmetric ab
    have cb := G.symmetric bc
    let one := all.erase a
    let two := one.erase b
    let three := two.erase c
    have al : a∈all := List.mem_finRange _
    have bl : b∈one := (List.mem_erase_of_ne (ne ba)).2 (List.mem_finRange _)
    have cl : c∈two := (List.mem_erase_of_ne (ne cb)).2
      ((List.mem_erase_of_ne (ne ca)).2 (List.mem_finRange _))
    have oneSize : one.length=19 := by rw [List.length_erase_of_mem al,List.length_finRange]
    have twoSize : two.length=18 := by rw [List.length_erase_of_mem bl,oneSize]
    have threeSize : three.length=17 := by rw [List.length_erase_of_mem cl,twoSize]
    have first := G.edgeCountIn_erase al
    have second := G.edgeCountIn_erase bl
    have third := G.edgeCountIn_erase cl
    have bPay := degree_erase_adj G al ba
    have cFirst := degree_erase_adj G al ca
    have cSecond := degree_erase_adj G bl cb
    have aDegree := regular a
    have bDegree := regular b
    have cDegree := regular c
    have rich : 73≤G.edgeCountIn three := by
      change G.edgeCountIn all=G.edgeCountIn one+d a at first
      change G.edgeCountIn one=G.edgeCountIn two+G.degreeIn one b at second
      change G.edgeCountIn two=G.edgeCountIn three+G.degreeIn two c at third
      change d b=G.degreeIn one b+1 at bPay
      change d c=G.degreeIn one c+1 at cFirst
      change G.degreeIn one c=G.degreeIn two c+1 at cSecond
      omega
    exact contains_of_family G three (((List.nodup_finRange 20).erase a).erase b |>.erase c)
      (by rw [threeSize];omega) (by rw [threeSize];omega)
  exact triangle_free_regular G regular triangle

#print axioms contains
end Erdos556External.C8OrderTwenty
