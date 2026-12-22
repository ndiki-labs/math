module
import all OddWideShore

namespace Erdos556External.OddWideShore
open Erdos556 RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph (8*m+1)} {A B E : Finset (V m)} {f : V m→V m}

namespace Weak

structure Thin (G : Graph (8*m+1)) (A B E : Finset (V m)) (f : V m→V m) : Prop where
  left : Free G A
  right : Free G B
  sep : Disjoint A B
  off : Disjoint (A∪B) E
  total : A.card+B.card+E.card=8*m+1
  anchored : ∀ x∈E,∀ y∈E,G.Adj x y→
    ((f x∈A ∧ f y∈A) ∨ (f x∈B ∧ f y∈B)) → f x=f y
  touch : ∀ x∈E,∀ a∈A∪B,G.Adj x a→a=f x
  stable : ∀ X : Finset (V m),Free G X → X.card≤4*m-4
  clear : ∀ U W : Finset (V m),Free G U → Disjoint U W →
    (∀ x∈W,∀ y∈U,¬G.Adj x y) → 3*m+1≤U.card → U.card+W.card≤4*m

variable (F : Thin G A B E f)
include F

theorem flip : Thin G B A E f where
  left := F.right
  right := F.left
  sep := F.sep.symm
  off := by rw [Finset.union_comm];exact F.off
  total := by rw [add_comm B.card];exact F.total
  anchored := fun x hx y hy edge same=>F.anchored x hx y hy edge same.symm
  touch := by rw [Finset.union_comm];exact F.touch
  stable := F.stable
  clear := F.clear

theorem avoid (U W : Finset (V m)) (sub : U⊆A) (ext : W⊆E)
    (safe : ∀ x∈W,f x∉U) (large : 3*m+1≤U.card) : U.card+W.card≤4*m := by
  exact F.clear U W (fun _ hx _ hy=>F.left _ (sub hx) _ (sub hy))
    (F.off.mono (sub.trans Finset.subset_union_left) ext) (by
      intro x hx y hy e
      exact safe x hx ((F.touch _ (ext hx) _ (Finset.mem_union_left _ (sub hy)) e) ▸ hy)) large

theorem anchor_budget : B.card+(A∩E.image f).card≤4*m-4 := by
  let T:=A ∩ E.image f
  have rep (a) (ha:a∈T) : ∃ x∈E,f x=a := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
  choose g used labels using rep
  let R := (T.attach.image (fun a=>g a.val a.property))
  have size : R.card=T.card := by
    have inj : Function.Injective (fun a:↥T=>g a.val a.property) := by
      intro a b same
      exact Subtype.ext ((labels a.val a.property).symm.trans ((congrArg f same).trans (labels b.val b.property)))
    rw [show R=T.attach.image (fun a=>g a.val a.property) by rfl,
      Finset.card_image_of_injective _ inj,Finset.card_attach]
  have members (x) (hx : x∈R) : x∈E ∧ f x∈A := by
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨used a.val a.property,by rw [labels];exact (Finset.mem_inter.mp a.property).1⟩
  have dis : Disjoint B R:=F.off.mono Finset.subset_union_right (fun _ h=>(members _ h).1)
  have between (x) (hx:x∈R) (y) (hy:y∈B) : ¬G.Adj x y := by
    intro link
    have same:=F.touch _ (members _ hx).1 _ (Finset.mem_union_right _ hy) link
    exact Finset.disjoint_left.mp F.sep (members _ hx).2 (same ▸ hy)
  have valid : Free G (B∪R) := by
    intro x hx y hy edge
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · exact F.right _ a _ b edge
    · exact between _ b _ a (G.symmetric edge)
    · exact between _ a _ b edge
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp b
    have eq:=F.anchored _ (used u.val u.property) _ (used v.val v.property) edge (Or.inl (by
      rw [labels,labels]
      exact ⟨(Finset.mem_inter.mp u.property).1,(Finset.mem_inter.mp v.property).1⟩))
    rw [labels,labels] at eq
    have same : u=v:=Subtype.ext eq
    subst v
    exact G.loopless _ edge
  have bound:=F.stable _ valid
  rw [Finset.card_union_of_disjoint dis,size] at bound
  exact bound

theorem free_count : (A \ E.image f).card≤3*m := by
  by_contra! many
  have high:=avoid F (A \ E.image f) E Finset.sdiff_subset (Finset.Subset.refl _) (by
    intro x hx mem
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_image_of_mem _ hx)) many
  have l:=F.stable A F.left
  have r:=F.stable B F.right
  have n:=F.total
  have budget:=anchor_budget F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  omega

theorem limit : A.card+B.card≤7*m-4 := by
  have left:=free_count F
  have full:=Finset.card_sdiff_add_card_inter A (E.image f)
  have bound:=anchor_budget F
  omega


omit F in
private theorem charge {α : Type} (T : Finset α) (w : α→Nat) (h p b : Nat)
    (many : h≤T.card) (price : h*b<p)
    (paid : ∀ J⊆T,J.card=h → p≤∑ a∈J,w a) :
    p+(T.card-h)*(b+1)≤∑ a∈T,w a := by
  classical
  let Y:=T.filter (fun a=>w a≤b)
  have small : Y.card≤h := by
    by_contra! big
    obtain ⟨J,_,sub,size⟩:=Finset.exists_subsuperset_card_eq (Finset.empty_subset Y)
      (show (∅ : Finset α).card≤h by simp) (by omega : h≤Y.card)
    have cap:=paid J (sub.trans (Finset.filter_subset _ _)) size
    have upper := Finset.sum_le_sum (s:=J) (f:=w) (g:=fun _=>b)
      (fun a ha=>(Finset.mem_filter.mp (sub ha)).2)
    rw [Finset.sum_const,smul_eq_mul,size] at upper
    omega
  obtain ⟨J,keep,sub,size⟩:=Finset.exists_subsuperset_card_eq
    (show Y⊆T from Finset.filter_subset _ _) small many
  have lower:=paid J sub size
  have remain (a) (ha:a∈T \ J) : b+1≤w a := by
    obtain ⟨old,out⟩:=Finset.mem_sdiff.mp ha
    exact Nat.lt_of_not_ge (fun le=>out (keep (Finset.mem_filter.mpr ⟨old,le⟩)))
  have bounds := Finset.sum_le_sum remain
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff_of_subset sub,size] at bounds
  have total:=Finset.sum_sdiff sub (f:=w)
  omega

private theorem weight (_stock : 10≤m) (big : 3*m+1≤A.card) (b : Nat)
    (price : (7*m-3-(A.card+B.card))*b<E.card-(m-1)) :
    E.card-(m-1)+(A.card-(3*m+1))*(b+1)≤(E.filter (fun x=>f x∈A)).card := by
  let U:=A \ E.image f
  let T:=A ∩ E.image f
  let h:=3*m+1-U.card
  have l:U.card≤3*m:=free_count F
  have cap:B.card+T.card≤4*m-4:=anchor_budget F
  have full:U.card+T.card=A.card:=Finset.card_sdiff_add_card_inter A (E.image f)
  have fee : h*b<E.card-(m-1):=
    (Nat.mul_le_mul_right b (show h≤7*m-3-(A.card+B.card) by unfold h;omega)).trans_lt price
  let row (a : V m):=E.filter (fun x=>f x=a)
  have rows (J : Finset (V m)) :
      ∑ a∈J,(row a).card=(E.filter (fun x=>f x∈J)).card := by
    rw [←Finset.card_biUnion]
    · congr 1
      ext x
      simp [row,and_comm]
    intro a _ b _ ne
    exact Finset.disjoint_left.mpr (fun _ h k=>ne (((Finset.mem_filter.mp h).2).symm.trans
      (Finset.mem_filter.mp k).2))
  have paid (J) (sub:J⊆T) (size:J.card=h) : E.card-(m-1)≤∑ a∈J,(row a).card := by
    have sep : Disjoint U J := Finset.disjoint_left.mpr (fun _ ha hb=>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (sub hb)).2)
    have exactSize : (U∪J).card=3*m+1 := by
      rw [Finset.card_union_of_disjoint sep,size]
      unfold h;omega
    let W:=E.filter (fun x=>f x∉J)
    have safe (x) (hx:x∈W) : f x∉U∪J := by
      obtain ⟨mem,no⟩:=Finset.mem_filter.mp hx
      exact fun h=>(Finset.mem_union.mp h).elim
        (fun old=>(Finset.mem_sdiff.mp old).2 (Finset.mem_image_of_mem f mem)) no
    have out:=avoid F (U∪J) W (Finset.union_subset Finset.sdiff_subset
      (sub.trans Finset.inter_subset_left)) (Finset.filter_subset _ _) safe (by omega)
    have total : (E.filter (fun x=>f x∈J)).card+W.card=E.card :=
      Finset.card_filter_add_card_filter_not (s:=E) (fun x=>f x∈J)
    rw [rows]
    omega
  have amount:=charge T (fun a=>(row a).card) h (E.card-(m-1)) b
    (by unfold h;omega) fee paid
  rw [rows,show T.card-h=A.card-(3*m+1) by unfold h;omega] at amount
  exact amount.trans (Finset.card_le_card (fun x hx=>by
    obtain ⟨mem,hit⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem,(Finset.mem_inter.mp hit).1⟩))

def ceiling (m : Nat) := if m≤12 then 6*m+4 else 7*m-8

def unitCost (m s : Nat) := (7*m+1-s)/(7*m-3-s)

omit F in
private theorem table : ∀ z : Fin 6, ∀ k : Fin 106,
    let m:=z.val+10
    let s:=k.val
    let r:=8*m+1-s
    let b:=unitCost m s
    ceiling m<s → s≤7*m-4 →
    ((7*m-3-s)*b<r-(m-1)) ∧
    r<r-(m-1)+(s-(6*m+1))*(b+1) ∧
    r<2*(r-(m-1))+(s-(6*m+2))*(b+1) := by decide +kernel

theorem order (low : 10≤m) (high : m≤15) : A.card+B.card≤ceiling m := by
  by_contra! excess
  have top:=limit F
  have all:=F.total
  have num:=table ⟨m-10,by omega⟩ ⟨A.card+B.card,by omega⟩
  dsimp only at num
  rw [show m-10+10=m by omega,show 8*m+1-(A.card+B.card)=E.card by omega] at num
  obtain ⟨charge,one,two⟩:=num excess top
  let b:=unitCost m (A.card+B.card)
  have both := Finset.card_le_card (show
      (E.filter (fun x=>f x∈A))∪(E.filter (fun x=>f x∈B))⊆E from
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ hx hy=>
    Finset.disjoint_left.mp F.sep (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2))] at both
  have large : 6*m+2≤A.card+B.card := by unfold ceiling at excess;split_ifs at excess<;>omega
  by_cases left : 3*m+1≤A.card
  · have a:=weight F low left b charge
    by_cases right : 3*m+1≤B.card
    · have c:=weight (flip F) low right b (by rw [add_comm B.card];exact charge)
      rw [show A.card+B.card-(6*m+2)=(A.card-(3*m+1))+(B.card-(3*m+1)) by omega,
        Nat.add_mul] at two
      unfold b at *
      omega
    have cmp:=Nat.mul_le_mul_right (b+1)
      (show A.card+B.card-(6*m+1)≤A.card-(3*m+1) by omega)
    unfold b at *
    omega
  have c:=weight (flip F) low (by omega) b (by rw [add_comm B.card];exact charge)
  have cmp:=Nat.mul_le_mul_right (b+1)
    (show A.card+B.card-(6*m+1)≤B.card-(3*m+1) by omega)
  unfold b at *
  omega

#print axioms order
end Weak

theorem order (F : Frame G A B E f) (low : 10≤m) (high : m≤15) :
    A.card+B.card≤Weak.ceiling m :=
  Weak.order (f:=f) (G:=G) (E:=E) ⟨F.left,F.right,F.sep,F.off,F.total,
    fun x hx y hy edge _=>F.anchored x hx y hy edge,F.touch,F.stable,F.clear⟩ low high

#print axioms order
end Erdos556External.OddWideShore
