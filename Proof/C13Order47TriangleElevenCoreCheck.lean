module
import all C13Order47TriangleTwelveCoreCheck
import all C13Order45TuranReturn

/-! Contact and chord certificates for the eleven-edge return, using
the same certificate rules for conflicts and cardinality as at length twelve. -/
namespace Erdos556External.C13Order47TriangleElevenCoreCheck

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13Order43MotifEmbedding (ModeOf embedding)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

open C13Order47TriangleTwelveCoreCheck (V decode ident Rule RuleTree Cover Fits conflicts counts Live)

def force (c : Nat) : Nat := 16*(c/8)+(11-c%8)

def base (i : Nat) : Bool :=
  let (a,b) := decode i
  if ha : a.val<15 then
    if hb : b.val<15 then C13Order43MotifModel.edge 0 ⟨a.val,ha⟩ ⟨b.val,hb⟩ else false
  else false

def candidate (c i : Nat) : Bool :=
  let (a,b) := decode i
  let k := 8*a.val+(11-b.val)
  decide (a.val<b.val) && !base i && !(c<64 && i==force c) &&
    (decide (a.val<12 ∧ 12≤b.val ∧ b.val<15) ||
      decide (c<64 ∧ b.val≤11 ∧ a.val+1<b.val ∧ a.val+(11-b.val)≤7 ∧ k/8+k%8≤c/8+c%8))

def domain (c : Nat) : List Nat := (List.range 256).filter (candidate c)

def cap (c : Nat) : Nat := if c=64 ∨ c/8+c%8≤2 then 28 else 41

def Links (c a b : Nat) (x y : V) : Prop :=
  let e := ident x y
  base e=true ∨ (c<64 ∧ e=force c) ∨ e=a ∨ e=b

instance (c a b : Nat) (x y : V) : Decidable (Links c a b x y) := by
  unfold Links
  infer_instance

def Proves (c : Nat) (r : Rule) : Prop :=
  let w := r.witness
  w.Nodup ∧
    ((w.length=13 ∧ ∀ i : Fin 13, Links c r.a r.b
      (w.getD i.val 0) (w.getD (Erdos556.next i).val 0)) ∨
     (w.length=4 ∧ ∀ i j : Fin 4,i≠j → Links c r.a r.b (w.getD i.val 0) (w.getD j.val 0)))

instance (c : Nat) (r : Rule) : Decidable (Proves c r) := by
  unfold Proves
  infer_instance

theorem noRule {n : Nat} {G : Graph n} {F : V ↪ Fin n} {c : Nat}
    (basic : ∀ i,base i=true → Live G F i)
    (forced : c<64 → Live G F (force c))
    (avoid : ¬G.ContainsCycle 13)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j → G.adj (f i) (f j)=true)
    {r : Rule} (ok : Proves c r) (liveA : Live G F r.a) (liveB : Live G F r.b) : False := by
  have live {x y : V} (h : Links c r.a r.b x y) : (relation G).Adj (F x) (F y) := by
    apply (priorTuran% C13Order47TriangleTwelveCoreCheck Erdos556External.C13Order47TriangleTwelveCoreCheck.liveEdge)
    rcases h with baseEdge|⟨fit,eq⟩|eq|eq
    · exact basic _ baseEdge
    · exact eq ▸ forced fit
    · exact eq ▸ liveA
    · exact eq ▸ liveB
  obtain ⟨nodup,case⟩ := ok
  have injective {k : Nat} (len : r.witness.length=k) :
      Function.Injective (fun i : Fin k=>F (r.witness.getD i.val 0)) := by
    intro i j same
    apply Fin.ext
    exact (nodup.getD_inj (len.symm ▸ i.isLt) (len.symm ▸ j.isLt)).mp (F.injective same)
  rcases case with ⟨len,edges⟩|⟨len,edges⟩
  · refine avoid ⟨fun i=>F (r.witness.getD i.val 0),injective len,?_⟩
    intro i j step
    have eq : j=Erdos556.next i := Fin.ext step
    subst j
    exact live (edges i)
  exact noFour ⟨⟨fun i=>F (r.witness.getD i.val 0),injective len⟩,fun i j ne=>live (edges i j ne)⟩

def room (c : Nat) : Nat := cap c - (if c<64 then 17 else 16)

def Verified (c : Nat) (rules : RuleTree) (stock : List Nat) (tree : Cover) : Prop :=
  rules.all (fun r=>decide (Proves c r))=true ∧
  (domain c).all (fun i=>stock.contains i || conflicts rules i i)=true ∧
  Fits rules stock (room c) tree=true

instance (c : Nat) (rules : RuleTree) (stock : List Nat) (tree : Cover) :
    Decidable (Verified c rules stock tree) := by unfold Verified;infer_instance

theorem paid {n : Nat} {G : Graph n} {F : V ↪ Fin n} {c : Nat}
    (basic : ∀ i,base i=true → Live G F i) (forced : c<64 → Live G F (force c))
    (avoid : ¬G.ContainsCycle 13)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j → G.adj (f i) (f j)=true)
    (S : Finset Nat) (covered : ∀ s∈S,s∈domain c) (actual : ∀ s∈S,Live G F s)
    {rules : RuleTree} {stock : List Nat} {tree : Cover} (check : Verified c rules stock tree) :
    S.card≤room c := by
  have consistent (a b : Nat) (hit : conflicts rules a b=true) (left : a∈S) (right : b∈S) : False := by
    obtain ⟨r,test,sameL,sameR⟩ :=
      (priorTuran% C13Order47TriangleTwelveCoreCheck Erdos556External.C13Order47TriangleTwelveCoreCheck.sound) check.1 hit
    have pay := noRule basic forced avoid noFour (of_decide_eq_true test)
    by_cases order : a≤b
    · rw [min_eq_left order] at sameL
      rw [max_eq_right order] at sameR
      exact pay (actual _ (sameL ▸ left)) (actual _ (sameR ▸ right))
    have reverse := Nat.le_of_lt (Nat.lt_of_not_ge order)
    rw [min_eq_right reverse] at sameL
    rw [max_eq_left reverse] at sameR
    exact pay (actual _ (sameL ▸ right)) (actual _ (sameR ▸ left))
  apply counts rules consistent stock (room c) tree _ check.2.2
  intro a ha
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check.2.1 a (covered a ha)) with ok|hit
  · exact List.contains_iff_mem.mp ok
  exact (consistent a a hit ha ha).elim

end Erdos556External.C13Order47TriangleElevenCoreCheck
