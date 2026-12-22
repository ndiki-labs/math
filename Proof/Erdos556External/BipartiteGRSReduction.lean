module
import all Erdos556External.BipartiteVertexDeletion
import all Erdos556External.BipartiteBalancedGRS
import all Erdos556External.BipartitePathLowDegree

/-! Christian Hissibini. The exact remaining connected cases of the
GRS induction are one low-degree vertex on the larger side and one
low-degree opposite pair in a balanced graph. -/
namespace Erdos556External.BipartiteGRSReduction

open Erdos556.OddWindows SimpleGraph
open BipartiteDisconnectedGRS (Part)
open BipartiteVertexDeletion BipartiteComponentBudget
open scoped Classical
set_option autoImplicit false
universe u

noncomputable abbrev population {V : Type u} (side : V → Bool) (b : Bool) : Nat :=
  Nat.card (Part side b)

def Bound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (c : Nat) : Prop :=
  let a := population side false
  let b := population side true
  (G.edgeFinset.card : ℚ) ≤ bound c (min (a : ℚ) (b : ℚ)) (max (a : ℚ) (b : ℚ))

/-- The part of Jackson's result needed to erase a vertex of the larger side. -/
def UnbalancedStep (c : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool), (∀ x y,G.Adj x y → side x≠side y) →
    G.Connected → c<population side false → population side false≤2*c →
    population side false<population side true →
    (¬ Nonempty (Path G.Adj (2*c+2))) → ∃ y,side y=true ∧ G.degree y≤c

/-- The exact consequence of GRS Lemma 3 used in the balanced deletion. -/
def BalancedStep (c : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool), (∀ x y,G.Adj x y → side x≠side y) →
    G.Connected → c+1<population side false → population side false≤2*c →
    population side false=population side true →
    (¬ Nonempty (Path G.Adj (2*c+2))) →
    ∃ x y,side x=false ∧ side y=true ∧ G.degree x+G.degree y≤c

private theorem at_least_twice {a b c : ℚ} (positive : 0<c) (ha : 2*c≤a) (hb : 2*c≤b) :
    bound c (min a b) (max a b)=c*(a+b-2*c) := by
  have below : 2*c≤min a b := le_min ha hb
  have small : ¬min a b≤c := by linarith
  by_cases interior : min a b≤2*c
  · have same : min a b=2*c := le_antisymm interior below
    rw [bound,if_neg small,if_pos interior]
    have total : min a b+max a b=a+b := min_add_max _ _
    rw [same] at total
    have equal : max a b=a+b-2*c := by linarith
    rw [equal]
  · rw [bound,if_neg small,if_neg interior,min_add_max]

/-- For two large sides, erasing a vertex of degree at most c consumes
at most the c edges lost from the induction budget. -/
theorem large_sides {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (side : V → Bool) {c : Nat} (positive : 0<c)
    (left : 2*c<population side false) (right : 2*c<population side true)
    (v : V) (few : G.degree v≤c) (smaller : Bound (erase G v) (restricted side) c) :
    Bound G side c := by
  let a : ℚ := population side false
  let b : ℚ := population side true
  let a' : ℚ := population (@restricted V v side) false
  let b' : ℚ := population (@restricted V v side) true
  have lossL : population (@restricted V v side) false+(if side v=false then 1 else 0) = population side false := count_side side false v
  have lossR : population (@restricted V v side) true+(if side v=true then 1 else 0) = population side true := count_side side true v
  have counts : population (@restricted V v side) false+population (@restricted V v side) true+1 =
      population side false+population side true := by
    cases hv : side v <;> simp only [hv,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,Nat.add_zero] at lossL lossR <;>
      omega
  have al : 2*(c : ℚ)≤a' := by
    dsimp only [a']
    have q : 2*c≤population (@restricted V v side) false := by split at lossL <;> omega
    exact_mod_cast q
  have bl : 2*(c : ℚ)≤b' := by
    dsimp only [b']
    have q : 2*c≤population (@restricted V v side) true := by split at lossR <;> omega
    exact_mod_cast q
  have nonzero : 0<(c : ℚ) := by exact_mod_cast positive
  have mass : a'+b'+1=a+b := by dsimp only [a,b,a',b']; exact_mod_cast counts
  have topL : 2*(c : ℚ)≤a := by
    dsimp only [a]
    exact_mod_cast left.le
  have topR : 2*(c : ℚ)≤b := by
    dsimp only [b]
    exact_mod_cast right.le
  change ((erase G v).edgeFinset.card : ℚ)≤ bound c (min a' b') (max a' b') at smaller
  change (G.edgeFinset.card : ℚ) ≤ bound c (min a b) (max a b)
  rw [at_least_twice nonzero al bl] at smaller
  rw [at_least_twice nonzero topL topR]
  have original : (((erase G v).edgeFinset.card : Nat) : ℚ)+(G.degree v : ℚ)=G.edgeFinset.card := by
    exact_mod_cast (count_edges G v)
  have allowance : (G.degree v : ℚ)≤c := by exact_mod_cast few
  have increase : (c : ℚ)*(a'+b'-2*c)+c=c*(a+b-2*c) := by
    have shift : a+b-2*c=(a'+b'-2*c)+1 := by linarith
    rw [shift]
    ring
  linarith only [original,allowance,increase,smaller]

/-- For unequal intermediate sides, a low-degree vertex on the larger
side preserves the smaller side and spends at most one c increment. -/
theorem intermediate {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (side : V → Bool) {c : Nat}
    (left : c<population side false) (limit : population side false≤2*c)
    (more : population side false<population side true) {v : V}
    (right : side v=true) (few : G.degree v≤c) (smaller : Bound (erase G v) (restricted side) c) :
    Bound G side c := by
  let a : ℚ := population side false
  let b : ℚ := population side true
  let b' : ℚ := population (@restricted V v side) true
  have leftSame : population (@restricted V v side) false=population side false := by
    simpa [right] using count_side side false v
  have rightOne : population (@restricted V v side) true+1=population side true := by
    simpa [right] using count_side side true v
  have below : a≤b' := by
    dsimp only [a,b']
    have h : population side false≤population (@restricted V v side) true := by omega
    exact_mod_cast h
  have top : a≤b := by dsimp only [a,b]; exact_mod_cast more.le
  have mass : b'+1=b := by dsimp only [b',b]; exact_mod_cast rightOne
  have first : ¬a≤(c : ℚ) := by
    have h : (c : ℚ)<a := by dsimp only [a];exact_mod_cast left
    linarith
  have second : a≤2*(c : ℚ) := by dsimp only [a];exact_mod_cast limit
  simp only [Bound,leftSame] at smaller
  change ((erase G v).edgeFinset.card : ℚ)≤ bound c (min a b') (max a b') at smaller
  change (G.edgeFinset.card : ℚ)≤ bound c (min a b) (max a b)
  rw [min_eq_left below,max_eq_right below,bound,if_neg first,if_pos second] at smaller
  rw [min_eq_left top,max_eq_right top,bound,if_neg first,if_pos second]
  have old : ((erase G v).edgeFinset.card : ℚ)+(G.degree v : ℚ)=G.edgeFinset.card := by
    exact_mod_cast (count_edges G v)
  have allowance : (G.degree v : ℚ)≤c := by exact_mod_cast few
  have growth : (c : ℚ)*b'+c=c*b := by rw [← mass];ring
  linarith only [old,allowance,smaller,growth]

/-- For equal intermediate sides above the base, erase opposite vertices
whose degrees sum to at most c. Both populations decrease by one. -/
theorem balanced {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (side : V → Bool) {c : Nat}
    (left : c+1<population side false) (limit : population side false≤2*c)
    (equal : population side false=population side true) {x y : V}
    (atLeft : side x=false) (atRight : side y=true) (distinct : y≠x)
    (few : G.degree x+G.degree y≤c)
    (smaller : Bound (erase (erase G x) (⟨y,distinct⟩ : Remain x)) (restricted (@restricted V x side)) c) :
    Bound G side c := by
  let v : Remain x := ⟨y,distinct⟩
  let side₁ : Remain x → Bool := restricted side
  let side₂ : Remain v → Bool := restricted side₁
  have left₁ : population side₁ false+1=population side false := by
    simpa [side₁,atLeft] using count_side side false x
  have right₁ : population side₁ true=population side true := by
    simpa [side₁,atLeft] using count_side side true x
  have left₂ : population side₂ false=population side₁ false := by
    have sh : side₁ v=true := atRight
    simpa [side₂,sh] using count_side side₁ false v
  have right₂ : population side₂ true+1=population side₁ true := by
    have sh : side₁ v=true := atRight
    simpa [side₂,sh] using count_side side₁ true v
  have same : population side₂ false=population side₂ true := by omega
  let a : ℚ := population side false
  let a' : ℚ := population side₂ false
  have aSmall : ¬a≤(c : ℚ) := by
    have na : c<population side false := by omega
    have qa : (c : ℚ)<a := by dsimp only [a]; exact_mod_cast na
    linarith
  have aLarge : a≤2*(c : ℚ) := by dsimp only [a];exact_mod_cast limit
  have nextSmall : ¬a'≤(c : ℚ) := by
    have na : c<population side₂ false := by omega
    have qa : (c : ℚ)<a' := by dsimp only [a'];exact_mod_cast na
    linarith
  have nextLarge : a'≤2*(c : ℚ) := by
    have na : population side₂ false≤2*c := by omega
    dsimp only [a']
    exact_mod_cast na
  have delta : a'+1=a := by
    have na : population side₂ false+1=population side false := by omega
    dsimp only [a',a]
    exact_mod_cast na
  change ((erase (erase G x) v).edgeFinset.card : ℚ)≤
    bound c (min (population side₂ false : ℚ) (population side₂ true : ℚ))
            (max (population side₂ false : ℚ) (population side₂ true : ℚ)) at smaller
  change (G.edgeFinset.card : ℚ)≤
    bound c (min (population side false : ℚ) (population side true : ℚ))
            (max (population side false : ℚ) (population side true : ℚ))
  rw [← same,min_self,max_self,bound,if_neg nextSmall,if_pos nextLarge] at smaller
  rw [← equal,min_self,max_self,bound,if_neg aSmall,if_pos aLarge]
  have edgeSumN : (erase (erase G x) v).edgeFinset.card+(erase G x).degree v+G.degree x=G.edgeFinset.card := by
    rw [count_edges (erase G x) v,count_edges G x]
  have edgeSum : ((erase (erase G x) v).edgeFinset.card : ℚ)+
      ((erase G x).degree v : ℚ)+(G.degree x : ℚ)=G.edgeFinset.card := by
    exact_mod_cast edgeSumN
  have lossN : (erase G x).degree v+G.degree x≤c := by
    have drift := degree_le G v
    change (erase G x).degree v≤G.degree y at drift
    omega
  have lossQ : ((erase G x).degree v : ℚ)+(G.degree x : ℚ)≤c := by exact_mod_cast lossN
  have growth : (c : ℚ)*a'+c=c*a := by rw [← delta];ring
  linarith only [smaller,edgeSum,lossQ,growth]

private def flip_part {V : Type u} (part : V → Bool) (b : Bool) :
    Part (fun v => !part v) b ≃ Part part (!b) where
  toFun x := ⟨x.val,by
    have h := x.property
    cases p : part x.val <;> cases b <;> simp_all [p]⟩
  invFun x := ⟨x.val,by
    have h := x.property
    cases p : part x.val <;> cases b <;> simp_all [p]⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

private theorem canonical_edge_card {W : Type u} [Fintype W] (K : SimpleGraph W)
    [DecidableRel K.Adj] : (K.edgeFinset.card : ℚ) = Nat.card K.edgeSet := by
  have same : Nat.card K.edgeSet = K.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card,card_edgeSet]
  exact congrArg (fun q : Nat => (q : ℚ)) same.symm

private theorem from_actual_components {W : Type u} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (p : W → Bool) (c : Nat)
    (ord : population p false≤population p true)
    (localBounds : ∀ C : K.ConnectedComponent,
      Bound (V := ↥C) C.toSimpleGraph (fun v : ↥C => p v.val) c) :
    (K.edgeFinset.card : ℚ) ≤ bound (c : ℚ) (population p false) (population p true) := by
  refine BipartiteDisconnectedGRS.compose K p (c : ℚ) (by positivity) ord ?_
  intro C
  have thisComponent := localBounds C
  unfold Bound at thisComponent
  have sides (shade : Bool) : population (fun v : ↥C => p v.val) shade =
      Nat.card (BipartiteDisconnectedGRS.LocalPart p shade C) := by
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨⟨x.val.val,x.val.property⟩,x.property⟩
      invFun := fun x => ⟨⟨x.val.val,x.val.property⟩,x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [sides false,sides true] at thisComponent
  simpa only [canonical_edge_card] using thisComponent

/-- The whole GRS numerical upper bound follows once the two stated
degree-production cases are proved on connected intermediate graphs. -/
theorem from_degree_steps {c : Nat} (positive : 0<c)
    (unbalancedStep : UnbalancedStep.{u} c) (balancedStep : BalancedStep.{u} c)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (proper : ∀ x y,G.Adj x y → side x≠side y)
    (absent : ¬ Nonempty (Path G.Adj (2*c+2))) : Bound G side c := by
  classical
  let Claim (n : Nat) := ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj], Fintype.card W=n →
    ∀ part : W → Bool, (∀ x y,K.Adj x y → part x≠part y) →
    (¬ Nonempty (Path K.Adj (2*c+2))) → Bound K part c
  have proves : ∀ n,Claim n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro W _ _ K _ size part bip forbidden
      have descend {U : Type u} [Fintype U] [DecidableEq U] (J : SimpleGraph U)
          [DecidableRel J.Adj] (sm : Fintype.card U<n) (marks : U → Bool)
          (properJ : ∀ x y, J.Adj x y → marks x≠marks y)
          (freeJ : ¬Nonempty (Path J.Adj (2*c+2))) : Bound J marks c :=
        ih (Fintype.card U) sm U J rfl marks properJ freeJ
      have oriented (p : W → Bool) (crosses : ∀ x y,K.Adj x y → p x≠p y)
          (ord : population p false≤population p true) : Bound K p c := by
        let a := population p false
        let b := population p true
        have aOrder : (a : ℚ)≤b := by dsimp only [a,b];exact_mod_cast ord
        by_cases tiny : a≤c
        · have h : (a : ℚ)≤c := by exact_mod_cast tiny
          change (K.edgeFinset.card : ℚ)≤bound c (min (a : ℚ) b) (max (a : ℚ) b)
          rw [min_eq_left aOrder,max_eq_right aOrder,bound,if_pos h]
          have product : K.edgeFinset.card≤a*b := trivial_edges K p crosses
          exact_mod_cast product
        by_cases conn : K.Connected
        · have leftLarge : c<a := by omega
          by_cases medium : a≤2*c
          · by_cases same : a=b
            · by_cases atBase : a=c+1
              · have top : ¬ (a : ℚ)≤c := by
                  have cast : (c : ℚ)<a := by exact_mod_cast leftLarge
                  linarith
                have limit : (a : ℚ)≤2*(c : ℚ) := by exact_mod_cast medium
                change (K.edgeFinset.card : ℚ)≤bound c (min (a : ℚ) b) (max (a : ℚ) b)
                rw [min_eq_left aOrder,max_eq_right aOrder,bound,if_neg top,if_pos limit,← same,atBase]
                exact_mod_cast (BipartiteBalancedGRS.base_bound K p crosses c atBase (same.symm.trans atBase) forbidden)
              obtain ⟨x,y,xSide,ySide,degree⟩ :=
                balancedStep W K p crosses conn (by change c+1<a;omega) medium same forbidden
              have different : y≠x := by
                intro eq
                have contradiction : false=true := xSide.symm.trans ((congrArg p eq.symm).trans ySide)
                cases contradiction
              let v : Remain x := ⟨y,different⟩
              let q : Remain x → Bool := restricted p
              have smaller : Fintype.card (Remain v)<n := by
                rw [← size]
                exact (lower_order v).trans (lower_order x)
              have got := descend (erase (erase K x) v) smaller (restricted q)
                (fun _ _ edge => crosses _ _ edge) (no_path (no_path forbidden x) v)
              exact balanced K p (by change c+1<a;omega) medium same xSide ySide different degree got
            obtain ⟨v,place,degree⟩ :=
              unbalancedStep W K p crosses conn leftLarge medium (by change a<b;omega) forbidden
            have lower : Fintype.card (Remain v)<n := by rw [← size];exact lower_order v
            have got := descend (erase K v) lower (restricted p)
              (fun _ _ edge => crosses _ _ edge) (no_path forbidden v)
            exact intermediate K p leftLarge medium (by change a<b;omega) place degree got
          letI : Nonempty W := conn.nonempty
          obtain ⟨v,degree⟩ := BipartitePathLowDegree.exists_low_degree K p crosses c forbidden
          have lower : Fintype.card (Remain v)<n := by rw [← size];exact lower_order v
          have got := descend (erase K v) lower (restricted p)
            (fun _ _ edge => crosses _ _ edge) (no_path forbidden v)
          exact large_sides K p positive (by change 2*c<a;omega) (by change 2*c<b;omega) v degree got
        have smaller (C : K.ConnectedComponent) : Fintype.card (↥C)<n := by
          rw [← size]
          apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          intro surj
          have all (x : W) : K.connectedComponentMk x=C := by
            obtain ⟨v,rfl⟩ := surj x
            exact (ConnectedComponent.mem_supp_iff _ _).1 v.property
          haveI : Nonempty W := Nonempty.map Subtype.val C.connected_toSimpleGraph.nonempty
          exact conn ⟨fun x y => ConnectedComponent.exact ((all x).trans (all y).symm)⟩
        have localBounds (C : K.ConnectedComponent) :
            Bound (V := ↥C) C.toSimpleGraph (fun v : ↥C => p v.val) c := by
          exact @descend (↥C) (inferInstanceAs (Fintype ↥C))
            (inferInstanceAs (DecidableEq ↥C)) C.toSimpleGraph
            (inferInstanceAs (DecidableRel C.toSimpleGraph.Adj)) (smaller C)
            (fun v => p v.val) (fun x y edge => crosses x.val y.val edge)
            (BipartiteDisconnectedGRS.inherits_path_absence forbidden C)
        have assembled := from_actual_components K p c ord localBounds
        change (K.edgeFinset.card : ℚ)≤bound c (min (a : ℚ) b) (max (a : ℚ) b)
        rw [min_eq_left aOrder,max_eq_right aOrder]
        exact assembled
      by_cases ord : population part false≤population part true
      · exact oriented part bip ord
      let reverse (v : W) := !part v
      have revProper (x y : W) (edge : K.Adj x y) : reverse x≠reverse y := by
        intro same
        have different := bip x y edge
        cases px : part x <;> cases py : part y <;> simp_all [reverse,px,py]
      have left : population reverse false=population part true := Nat.card_congr (flip_part part false)
      have right : population reverse true=population part false := Nat.card_congr (flip_part part true)
      have ordered : population reverse false≤population reverse true := by rw [left,right];omega
      have swapped := oriented reverse revProper ordered
      simpa only [Bound,left,right,min_comm,max_comm] using swapped
  exact proves (Fintype.card V) V G rfl side proper absent

#check large_sides
#check intermediate
#check balanced
#check from_degree_steps
#print axioms large_sides
#print axioms intermediate
#print axioms balanced
#print axioms from_degree_steps

end Erdos556External.BipartiteGRSReduction
