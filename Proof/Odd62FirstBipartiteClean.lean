module
import all Erdos556External.BipartiteVertexDeletion
import all Erdos556External.BalancedCutProduct
import all Erdos556External.ActualCoreComponents

/-! At the first order of the 62--63 ramp, the actual bipartite block
can be cleaned by deleting at most two vertices. Charge each deletion
to the missing edges that disappear with that vertex. -/
namespace Erdos556External.Odd62FirstBipartiteClean

open SimpleGraph BipartiteDisconnectedGRS BipartiteVertexDeletion
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

private abbrev count {V : Type u} (part : V → Bool) (s : Bool) : Nat :=
  Nat.card (Part part s)

private def missing {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Bool) : Nat :=
  count part false * count part true - G.edgeFinset.card

/-- The number of missing pairs between the two shores. -/
def defect {V : Type u} (G : SimpleGraph V) (part : V → Bool) : Nat :=
  count part false * count part true - Nat.card G.edgeSet

theorem defect_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Bool) :
    defect G part = count part false * count part true - G.edgeFinset.card := by
  unfold defect
  rw [Nat.card_eq_fintype_card,card_edgeSet]

private theorem shores_total {V : Type u} [Fintype V] (part : V → Bool) :
    count part false + count part true = Fintype.card V := by
  classical
  let f : V ≃ Part part false ⊕ Part part true := {
    toFun := fun v => if h : part v=false then .inl ⟨v,h⟩
      else .inr ⟨v,by cases eq : part v <;> simp_all⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by intro v; cases h : part v <;> simp [h]
    right_inv := by
      rintro (⟨v,h⟩ | ⟨v,h⟩)
      · simp [h]
      · simp [h] }
  have equal := Fintype.card_congr f
  simpa only [count,Nat.card_eq_fintype_card,Fintype.card_sum] using equal.symm

private theorem erase_charge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y) (v : V) :
    missing (erase G v) (restricted part) + (count part (!part v) - G.degree v) =
      missing G part := by
  classical
  let nbh (w : G.neighborSet v) : Part part (!part v) := ⟨w.val,by
    have apart := cross v w.val w.property
    cases a : part v <;> cases b : part w.val <;> simp_all⟩
  have degreeBelow : G.degree v ≤ count part (!part v) := by
    have h := Fintype.card_le_of_injective nbh (fun _ _ he => Subtype.ext (congrArg (fun z : Part part (!part v) => z.val) he))
    simpa only [card_neighborSet_eq_degree,Nat.card_eq_fintype_card] using h
  have a := count_side part false v
  have b := count_side part true v
  change count (@restricted V v part) false+(if part v=false then 1 else 0)=count part false at a
  change count (@restricted V v part) true+(if part v=true then 1 else 0)=count part true at b
  have edges := count_edges G v
  have old := trivial_edges G part cross
  have next := trivial_edges (erase G v) (restricted part) (fun x y e=>cross x.val y.val e)
  change G.edgeFinset.card≤count part false*count part true at old
  change (erase G v).edgeFinset.card≤count (@restricted V v part) false*count (@restricted V v part) true at next
  dsimp only [missing]
  cases s : part v
  · simp only [s,↓reduceIte,Bool.not_false,Bool.false_eq_true,Nat.add_zero] at a b degreeBelow ⊢
    have products : count part false*count part true =
        count (@restricted V v part) false*count (@restricted V v part) true+ count part true := by
      calc
        _ = (count (@restricted V v part) false+1)*count (@restricted V v part) true :=
          congrArg₂ (·*·) a.symm b.symm
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,b]
    omega
  · simp only [s,↓reduceIte,Bool.not_true,Bool.true_eq_false,Nat.add_zero] at a b degreeBelow ⊢
    have products : count part false*count part true =
        count (@restricted V v part) false*count (@restricted V v part) true+ count part false := by
      calc
        _ = count (@restricted V v part) false*(count (@restricted V v part) true+1) :=
          congrArg₂ (·*·) a.symm b.symm
        _ = _ := by rw [Nat.mul_add,Nat.mul_one,a]
    omega

structure Cleaned {V : Type u} (G : SimpleGraph V)
    (part : V → Bool) (sizeFloor shoreFloor degreeFloor : Nat) where
  carrier : Type u
  finite : Fintype carrier
  included : carrier ↪ V
  size : sizeFloor ≤ @Fintype.card carrier finite
  shores : ∀ s, shoreFloor ≤ count (part ∘ included) s
  minimum : ∀ v, degreeFloor ≤ Nat.card ((G.comap included).neighborSet v)
  defect_le : defect (G.comap included) (part ∘ included) ≤ defect G part

private theorem trim {steps lower d : Nat} (room : steps+d≤lower)
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (stock : ∀ s, lower ≤ count part s)
    (sparseDefect : missing G part < (steps+1)*(lower-steps-d)) :
    Nonempty (Cleaned G part (Fintype.card V-steps) (lower-steps) (d+1)) := by
  induction steps generalizing V lower with
  | zero =>
    have minimum (x : V) : d+1≤G.degree x := by
      by_contra! small
      have below := stock (!part x)
      have price := erase_charge G part cross x
      simp only [Nat.zero_add,Nat.sub_zero,Nat.one_mul] at sparseDefect
      omega
    refine ⟨⟨V,inferInstance,Function.Embedding.refl V,by simp,?_,?_,le_rfl⟩⟩
    · intro s
      exact stock s
    · intro x
      change d+1≤Nat.card (G.neighborSet x)
      simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using minimum x
  | succ k ih =>
    by_cases all : ∀ x,d+1≤G.degree x
    · refine ⟨⟨V,inferInstance,Function.Embedding.refl V,Nat.sub_le _ _,?_,?_,le_rfl⟩⟩
      · intro s
        exact (Nat.sub_le _ _).trans (stock s)
      · intro x
        change d+1≤Nat.card (G.neighborSet x)
        simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using all x
    push Not at all
    obtain ⟨v,low⟩ := all
    let H := erase G v
    let side : Remain v → Bool := restricted part
    let base := lower-(k+1)-d
    have drop := erase_charge G part cross v
    have charge : base≤count part (!part v)-G.degree v := by
      have enough := stock (!part v)
      dsimp only [base]
      omega
    have identity : lower-1-k-d=base := by dsimp only [base];omega
    have defect : missing H side < (k+1)*(lower-1-k-d) := by
      rw [identity]
      change missing G part < (k+1+1)*base at sparseDefect
      rw [Nat.add_mul,Nat.one_mul] at sparseDefect
      change missing H side+_=_ at drop
      omega
    have after (s : Bool) : lower-1≤count side s := by
      have exactSize := count_side part s v
      have initial := stock s
      change count side s+(if part v=s then 1 else 0)=count part s at exactSize
      split_ifs at exactSize <;> omega
    obtain ⟨C⟩ := ih (lower:=lower-1) (by omega) H side (fun x y e=>cross x.val y.val e) after defect
    let embedding : Remain v ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have order := ActualCoreComponents.complement_order ({v}:Set V)
    rw [Set.ncard_singleton] at order
    have exactOrder : Nat.card (Remain v)+1=Nat.card V := by
      simpa only [←Nat.card_eq_fintype_card] using order
    have orderRemaining : Fintype.card (Remain v)+1=Fintype.card V := by
      simpa only [Nat.card_eq_fintype_card] using exactOrder
    have kept := C.size
    refine ⟨⟨C.carrier,C.finite,C.included.trans embedding,by omega,?_,?_,?_⟩⟩
    · intro s
      have plenty := C.shores s
      change _ ≤ count (part ∘ C.included.trans embedding) s at plenty
      omega
    · intro x
      exact C.minimum x
    · change Odd62FirstBipartiteClean.defect (H.comap C.included) (side ∘ C.included) ≤ _
      apply C.defect_le.trans
      rw [defect_eq,defect_eq]
      change missing H side ≤ missing G part
      change missing H side + (count part (!part v) - G.degree v) = missing G part at drop
      omega

private theorem side_not_tiny {m a b : Nat} (lo : 62≤m) (hi : m≤63)
    (total : a+b=4*m+1) (enough : 4*m*m+2≤a*b) : 2*m-10≤a := by
  by_contra! small
  have h : (a : Int) ≤ 2*(m : Int)-11 := by omega
  have h' : 2*(m : Int)-11 ≤ (b : Int) := by omega
  have signs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have balance : (a : Int)+(b : Int)=4*(m : Int)+1 := by omega
  have lower : 4*(m : Int)*(m : Int)+2≤(a : Int)*(b : Int) := by exact_mod_cast enough
  have identity :
      (2*(m : Int)-11-(a : Int))*((b : Int)-(2*(m : Int)-11)) =
        (2*(m : Int)-11)*(2*(m : Int)+12)-(a : Int)*(b : Int) := by
    have bForm : (b : Int)=4*(m : Int)+1-(a : Int) := by omega
    rw [bForm]
    ring
  rw [identity] at signs
  nlinarith only [lower,signs,show (m : Int)≤63 by omega]

theorem defect_first_order {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (part : V → Bool) (size : Fintype.card V=4*m+1)
    (enough : 4*m*m+2≤G.edgeFinset.card) :
    defect G part≤2*m-2 := by
  have sum := (shores_total part).trans size
  have cap := BalancedCutProduct.product_cap (count part false) (count part true)
  rw [sum,show (4*m+1)*(4*m+1)=4*(4*m*m+2*m)+1 by ring] at cap
  rw [defect_eq]
  omega

/-- The actual cleaned bipartite departure has order at least (4m-1),
both shores of order at least (2m-12), and minimum degree (m+3). -/
theorem clean_first_order {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (lo : 62≤m) (hi : m≤63) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (size : Fintype.card V=4*m+1)
    (enough : 4*m*m+2≤G.edgeFinset.card) :
    Nonempty (Cleaned G part (4*m-1) (2*m-12) (m+3)) := by
  have sum := (shores_total part).trans size
  have edgeCeiling : G.edgeFinset.card≤count part false*count part true := trivial_edges G part cross
  have prodEnough := enough.trans edgeCeiling
  have sides (s : Bool) : 2*m-10≤count part s := by
    cases s
    · exact side_not_tiny lo hi sum prodEnough
    exact side_not_tiny lo hi (by rw [Nat.add_comm];exact sum) (by simpa only [Nat.mul_comm (count part true) (count part false)] using prodEnough)
  have fewer : missing G part≤2*m-2 := by
    have h := defect_first_order G part size enough
    rw [defect_eq] at h
    exact h
  have budget : missing G part < (2+1)*(2*m-10-2-(m+2)) := by omega
  have clean := trim (steps:=2) (by omega : 2+(m+2)≤2*m-10)
    G part cross sides budget
  simpa only [size,show 4*m+1-2=4*m-1 by omega,
    show 2*m-10-2=2*m-12 by omega] using clean

#print axioms clean_first_order
#print axioms defect_first_order

end

end Erdos556External.Odd62FirstBipartiteClean
