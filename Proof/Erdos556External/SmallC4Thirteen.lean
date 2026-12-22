module
import all Erdos556.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Private necessary finite base of Appendix A. Christian Hissibini.
Selected before production in FINITE-C4-THIRTEEN-SELECTION-r1.md.
Only actual vertices, wedges, edges and triangles are counted. No table of
Ramsey numbers and no enumeration of graphs or colourings is assumed.
DRAFT: no scientific closure before independent replay and admission. -/
namespace Erdos556External.SmallC4Thirteen
open scoped Classical BigOperators
set_option autoImplicit false
noncomputable section

private abbrev V := Fin 13
private def edge (colour : Erdos556.EdgeColouring 13) (c : Fin 3) (u v : V) : Prop :=
  u ≠ v ∧ colour u v = c
private abbrev Neighbour (colour : Erdos556.EdgeColouring 13) (v : V) (c : Fin 3) :=
  {w : V // edge colour c v w}
private def degree (colour : Erdos556.EdgeColouring 13) (v : V) (c : Fin 3) : Nat :=
  Nat.card (Neighbour colour v c)
private abbrev DistinctPair (A : Type) := {p : A × A // p.1 ≠ p.2}

private theorem card_fin (n : Nat) : Nat.card (Fin n)=n := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_fin n

private theorem complement_card {A : Type} [Fintype A] (D : Set A) :
    Nat.card ↥(Dᶜ) + D.ncard = Nat.card A := by
  classical
  simpa only [Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card] using
    Set.ncard_compl_add_ncard D

private theorem other_card {A : Type} [Fintype A] (a : A) :
    Nat.card ↥(({a} : Set A)ᶜ) = Nat.card A - 1 := by
  have h := complement_card ({a} : Set A)
  rw [Set.ncard_singleton] at h
  omega

private theorem pair_card (A : Type) [Fintype A] :
    Nat.card (DistinctPair A) = Nat.card A * (Nat.card A - 1) := by
  classical
  let E : DistinctPair A ≃ Σ a : A, ↥(({a} : Set A)ᶜ) :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, by simpa using Ne.symm p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.2.val), by
        have h : p.2.val ≠ p.1 := by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using p.2.property
        exact Ne.symm h⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  rw [Nat.card_congr E, Nat.card_sigma]
  simp only [other_card]
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Nat.card_eq_fintype_card]

private theorem onto_of_equal_card {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (injective : Function.Injective f)
    (same : Nat.card A = Nat.card B) : Function.Surjective f := by
  classical
  intro b
  by_contra absent
  let g : A → ↥(({b} : Set B)ᶜ) := fun a => ⟨f a, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro equal
    exact absent ⟨a, equal⟩⟩
  have gi : Function.Injective g := by
    intro a a' equal
    exact injective (congrArg Subtype.val equal)
  have upper := Nat.card_le_card_of_injective g gi
  have total := complement_card ({b} : Set B)
  rw [Set.ncard_singleton] at total
  omega

private theorem common_unique (colour : Erdos556.EdgeColouring 13)
    (symmetric : ∀ u v, colour u v = colour v u)
    (absent : ¬ Erdos556.MonochromaticCycle 4 colour)
    (c : Fin 3) (x y a b : V) (different : x ≠ y)
    (ax : edge colour c a x) (ay : edge colour c a y)
    (bx : edge colour c b x) (by' : edge colour c b y) : a = b := by
  by_contra distinct
  apply absent
  let vertices : Fin 4 → V := fun i =>
    if i.val = 0 then x else if i.val = 1 then a else if i.val = 2 then y else b
  refine ⟨vertices, ?_, c, ?_⟩
  · intro i j equal
    have nax := ax.1
    have nay := ay.1
    have nbx := bx.1
    have nby := by'.1
    fin_cases i <;> fin_cases j <;> simp_all [vertices]
  · intro i
    fin_cases i
    · simpa [vertices, Erdos556.next, symmetric x a] using ax.2
    · simpa [vertices, Erdos556.next] using ay.2
    · simpa [vertices, Erdos556.next, symmetric y b] using by'.2
    · simpa [vertices, Erdos556.next] using bx.2

private abbrev Wedge (colour : Erdos556.EdgeColouring 13) :=
  {w : V × Fin 3 × V × V //
    edge colour w.2.1 w.1 w.2.2.1 ∧ edge colour w.2.1 w.1 w.2.2.2 ∧
    w.2.2.1 ≠ w.2.2.2}
private def encode {colour : Erdos556.EdgeColouring 13} (w : Wedge colour) :
    Fin 3 × DistinctPair V := (w.val.2.1, ⟨(w.val.2.2.1,w.val.2.2.2),w.property.2.2⟩)
private def moment (colour : Erdos556.EdgeColouring 13) (v : V) : Nat :=
  ∑ c : Fin 3, degree colour v c * (degree colour v c - 1)

private theorem encode_injective (colour : Erdos556.EdgeColouring 13)
    (symmetric : ∀ u v, colour u v = colour v u)
    (absent : ¬ Erdos556.MonochromaticCycle 4 colour) :
    Function.Injective (@encode colour) := by
  intro w z equal
  have hc := congrArg (fun p : Fin 3 × DistinctPair V => p.1) equal
  have hx := congrArg (fun p : Fin 3 × DistinctPair V => p.2.val.1) equal
  have hy := congrArg (fun p : Fin 3 × DistinctPair V => p.2.val.2) equal
  dsimp only [encode] at hc hx hy
  have centre := common_unique colour symmetric absent w.val.2.1
    w.val.2.2.1 w.val.2.2.2 w.val.1 z.val.1 w.property.2.2
    w.property.1 w.property.2.1
    (by simpa only [hc,hx] using z.property.1)
    (by simpa only [hc,hy] using z.property.2.1)
  apply Subtype.ext
  exact Prod.ext centre (Prod.ext hc (Prod.ext hx hy))

private theorem wedge_card (colour : Erdos556.EdgeColouring 13) :
    Nat.card (Wedge colour) = ∑ v : V, moment colour v := by
  classical
  let E : Wedge colour ≃ Σ v : V, Σ c : Fin 3, DistinctPair (Neighbour colour v c) :=
    { toFun := fun w => ⟨w.val.1,w.val.2.1,
        ⟨(⟨w.val.2.2.1,w.property.1⟩,⟨w.val.2.2.2,w.property.2.1⟩),by
          intro equal
          exact w.property.2.2 (congrArg Subtype.val equal)⟩⟩
      invFun := fun w => ⟨(w.1,w.2.1,w.2.2.val.1.val,w.2.2.val.2.val),
        w.2.2.val.1.property,w.2.2.val.2.property,by
          intro equal
          exact w.2.2.property (Subtype.ext equal)⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  rw [Nat.card_congr E]
  simp only [Nat.card_sigma, pair_card, moment, degree]

private theorem row_sum (colour : Erdos556.EdgeColouring 13) (v : V) :
    ∑ c : Fin 3, degree colour v c = 12 := by
  classical
  let E : (Σ c : Fin 3, Neighbour colour v c) ≃ ↥(({v} : Set V)ᶜ) :=
    { toFun := fun w => ⟨w.2.val,by simpa using Ne.symm w.2.property.1⟩
      invFun := fun w => ⟨colour v w.val,⟨w.val,by
        constructor
        · have h : w.val ≠ v := by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using w.property
          exact Ne.symm h
        · rfl⟩⟩
      left_inv := by
        rintro ⟨c,w,ne,equal⟩
        dsimp only
        cases equal
        rfl
      right_inv := by intro w; rfl }
  have h := Nat.card_congr E
  rw [Nat.card_sigma] at h
  change (∑ c : Fin 3, degree colour v c)=Nat.card ↥(({v} : Set V)ᶜ) at h
  rw [other_card] at h
  simpa only [card_fin] using h

private theorem row_arithmetic (a b c : Nat) (total : a+b+c=12) :
    36 ≤ a*(a-1)+b*(b-1)+c*(c-1) ∧
    (a*(a-1)+b*(b-1)+c*(c-1)=36 → a=4 ∧ b=4 ∧ c=4) := by
  have pred (d : Nat) : (d : Int)*((d-1 : Nat) : Int)=(d : Int)^2-d := by
    cases d with
    | zero => simp
    | succ d => simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]; ring
  have expression : ((a*(a-1)+b*(b-1)+c*(c-1) : Nat) : Int)=
      36+((a : Int)-4)^2+((b : Int)-4)^2+((c : Int)-4)^2 := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [pred a,pred b,pred c]
    have identity : (a : Int)^2-a+((b : Int)^2-b)+((c : Int)^2-c)=
        36+((a : Int)-4)^2+((b : Int)-4)^2+((c : Int)-4)^2+
        7*((a : Int)+b+c-12) := by ring
    have sumZ : (a : Int)+b+c=12 := by omega
    rw [identity,sumZ]
    ring
  have q0 := sq_nonneg ((a : Int)-4)
  have q1 := sq_nonneg ((b : Int)-4)
  have q2 := sq_nonneg ((c : Int)-4)
  constructor
  · omega
  · intro exact
    have z0 : ((a : Int)-4)^2=0 := by omega
    have z1 : ((b : Int)-4)^2=0 := by omega
    have z2 : ((c : Int)-4)^2=0 := by omega
    have e0 := (sq_eq_zero_iff).mp z0
    have e1 := (sq_eq_zero_iff).mp z1
    have e2 := (sq_eq_zero_iff).mp z2
    omega

private theorem sum_three (f : Fin 3 → Nat) : (∑ c, f c)=f 0+f 1+f 2 := by
  classical
  have all : (Finset.univ : Finset (Fin 3))={0,1,2} := by
    ext i
    fin_cases i <;> simp
  rw [all]
  simp [Nat.add_assoc]

private theorem row_bound (colour : Erdos556.EdgeColouring 13) (v : V) :
    36 ≤ moment colour v ∧
    (moment colour v=36 → ∀ c, degree colour v c=4) := by
  have sum := row_sum colour v
  have arithmetic := row_arithmetic (degree colour v 0) (degree colour v 1)
    (degree colour v 2) (by simpa only [sum_three] using sum)
  have expanded : moment colour v = degree colour v 0*(degree colour v 0-1)+
      degree colour v 1*(degree colour v 1-1)+degree colour v 2*(degree colour v 2-1) := by
    exact sum_three _
  rw [expanded]
  refine ⟨arithmetic.1,?_⟩
  intro equal c
  have values := arithmetic.2 equal
  fin_cases c <;> simp_all

private abbrev Triangle (colour : Erdos556.EdgeColouring 13) :=
  {t : V × V × V // edge colour 0 t.1 t.2.1 ∧
    edge colour 0 t.2.1 t.2.2 ∧ edge colour 0 t.2.2 t.1}
private def rotate {colour : Erdos556.EdgeColouring 13} (t : Triangle colour) :
    Triangle colour := ⟨(t.val.2.1,t.val.2.2,t.val.1),t.property.2.1,t.property.2.2,t.property.1⟩
private abbrev CanonicalTriangle (colour : Erdos556.EdgeColouring 13) :=
  {t : Triangle colour // t.val.1.val < t.val.2.1.val ∧ t.val.1.val < t.val.2.2.val}
private def unrotate {colour : Erdos556.EdgeColouring 13}
    (p : CanonicalTriangle colour × Fin 3) : Triangle colour :=
  if p.2.val=0 then p.1.val else if p.2.val=1 then rotate p.1.val
    else rotate (rotate p.1.val)

private theorem triangles_divisible (colour : Erdos556.EdgeColouring 13) :
    3 ∣ Nat.card (Triangle colour) := by
  classical
  have injective : Function.Injective (@unrotate colour) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ equal
    have h0 := congrArg (fun t : Triangle colour => t.val.1.val) equal
    have h1 := congrArg (fun t : Triangle colour => t.val.2.1.val) equal
    have h2 := congrArg (fun t : Triangle colour => t.val.2.2.val) equal
    have a01 := a.property.1
    have a02 := a.property.2
    have b01 := b.property.1
    have b02 := b.property.2
    fin_cases i <;> fin_cases j <;> simp [unrotate,rotate] at h0 h1 h2
    all_goals try { omega }
    all_goals
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext; omega
        · apply Prod.ext
          · apply Fin.ext; omega
          · apply Fin.ext; omega
      · rfl
  have onto : Function.Surjective (@unrotate colour) := by
    intro t
    have ne01 := t.property.1.1
    have ne12 := t.property.2.1.1
    have ne20 := t.property.2.2.1
    have v01 : t.val.1.val≠t.val.2.1.val := fun h => ne01 (Fin.ext h)
    have v12 : t.val.2.1.val≠t.val.2.2.val := fun h => ne12 (Fin.ext h)
    have v20 : t.val.2.2.val≠t.val.1.val := fun h => ne20 (Fin.ext h)
    by_cases first : t.val.1.val<t.val.2.1.val ∧ t.val.1.val<t.val.2.2.val
    · exact ⟨(⟨t,first⟩,0),rfl⟩
    · by_cases second : t.val.2.1.val<t.val.2.2.val ∧ t.val.2.1.val<t.val.1.val
      · refine ⟨(⟨rotate t,second⟩,2),?_⟩
        apply Subtype.ext
        rfl
      · have third : t.val.2.2.val<t.val.1.val ∧ t.val.2.2.val<t.val.2.1.val := by omega
        refine ⟨(⟨rotate (rotate t),third⟩,1),?_⟩
        apply Subtype.ext
        rfl
  have cardinal := Nat.card_congr (Equiv.ofBijective (@unrotate colour) ⟨injective,onto⟩)
  simp only [Nat.card_prod,card_fin] at cardinal
  refine ⟨Nat.card (CanonicalTriangle colour),?_⟩
  omega

private theorem small_case : Erdos556.RamseyProperty 4 13 := by
  classical
  intro colour symmetric
  by_contra absent
  have injection := encode_injective colour symmetric absent
  have upper : Nat.card (Wedge colour)≤468 := by
    have h := Nat.card_le_card_of_injective (@encode colour) injection
    simpa only [Nat.card_prod,pair_card,card_fin] using h
  have lower : 468 ≤ ∑ v : V, moment colour v := by
    calc
      _ = ∑ _v : V, 36 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => (row_bound colour v).1)
  have count : Nat.card (Wedge colour)=468 := by rw [wedge_card] at upper ⊢; omega
  have exact_moment (v : V) : moment colour v=36 := by
    have base := (row_bound colour v).1
    by_contra notEqual
    have gain : ∀ w : V, 36+(if w=v then 1 else 0)≤moment colour w := by
      intro w
      have old := (row_bound colour w).1
      by_cases same : w=v
      · subst w; simp; omega
      · simp [same]; exact old
    have impossible : 469≤∑ w : V, moment colour w := by
      calc
        _ = ∑ w : V, (36+(if w=v then 1 else 0)) := by simp [Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun w _ => gain w)
    rw [←wedge_card, count] at impossible
    omega
  have regular (v : V) (c : Fin 3) : degree colour v c=4 :=
    (row_bound colour v).2 (exact_moment v) c
  have same : Nat.card (Wedge colour)=Nat.card (Fin 3 × DistinctPair V) := by
    rw [count,Nat.card_prod,pair_card]; simp only [card_fin]
  have onto := onto_of_equal_card (@encode colour) injection same
  have common (c : Fin 3) (x y : V) (different : x≠y) :
      ∃ a,edge colour c a x ∧ edge colour c a y := by
    obtain ⟨w,equal⟩ := onto (c,⟨(x,y),different⟩)
    have hc := congrArg (fun p : Fin 3 × DistinctPair V => p.1) equal
    have hx := congrArg (fun p : Fin 3 × DistinctPair V => p.2.val.1) equal
    have hy := congrArg (fun p : Fin 3 × DistinctPair V => p.2.val.2) equal
    dsimp only [encode] at hc hx hy
    refine ⟨w.val.1,?_,?_⟩
    · simpa only [hc,hx] using w.property.1
    · simpa only [hc,hy] using w.property.2.1
  let E := {p : V × V // edge colour 0 p.1 p.2}
  let split : E ≃ Σ v : V, Neighbour colour v 0 :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have edges : Nat.card E=52 := by
    rw [Nat.card_congr split,Nat.card_sigma]
    change (∑ v : V,degree colour v 0)=52
    simp [regular]
  let project : Triangle colour → E := fun t => ⟨(t.val.1,t.val.2.1),t.property.1⟩
  have pi : Function.Injective project := by
    intro t s equal
    have hu := congrArg (fun p : E => p.val.1) equal
    have hv := congrArg (fun p : E => p.val.2) equal
    dsimp only [project] at hu hv
    have last := common_unique colour symmetric absent 0 t.val.1 t.val.2.1
      t.val.2.2 s.val.2.2 t.property.1.1 t.property.2.2
      ⟨Ne.symm t.property.2.1.1,(symmetric _ _).trans t.property.2.1.2⟩
      (by simpa only [hu] using s.property.2.2)
      (by simpa only [hv] using
        (show edge colour 0 s.val.2.2 s.val.2.1 from
          ⟨Ne.symm s.property.2.1.1,(symmetric _ _).trans s.property.2.1.2⟩))
    apply Subtype.ext
    exact Prod.ext hu (Prod.ext hv last)
  have ps : Function.Surjective project := by
    intro p
    obtain ⟨w,wu,wv⟩ := common 0 p.val.1 p.val.2 p.property.1
    refine ⟨⟨(p.val.1,p.val.2,w),p.property,
      ⟨Ne.symm wv.1,(symmetric _ _).trans wv.2⟩,wu⟩,?_⟩
    rfl
  have triangles := Nat.card_congr (Equiv.ofBijective project ⟨pi,ps⟩)
  have divisibility := triangles_divisible colour
  rw [triangles,edges] at divisibility
  obtain ⟨k,impossible⟩ := divisibility
  omega

/-- The necessary first finite base, on the real unordered edges of K13. -/
theorem annexA_four : Erdos556.AnnexA 4 13 :=
  (Erdos556.annexA_iff_ramseyProperty (by decide : 2≤4)).2 small_case

theorem ramseyProperty_four : Erdos556.RamseyProperty 4 (4*4-3) :=
  (Erdos556.annexA_iff_ramseyProperty (by decide : 2≤4)).1 annexA_four

#print axioms annexA_four
#print axioms ramseyProperty_four
end
end Erdos556External.SmallC4Thirteen
