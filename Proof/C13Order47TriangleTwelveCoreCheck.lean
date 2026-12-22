module
import all C13Order43MotifEmbedding
import all C13Order45MaxChord

/-! Certificates on the triangle and its fixed twelve-edge return.
A rejection records either an exact cycle or a four-clique formed by
specified optional edges. A cover pays for compatible optional edges. -/
namespace Erdos556External.C13Order47TriangleTwelveCoreCheck

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13Order43MotifEmbedding (ModeOf embedding)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev V := Fin 16

def decode (i : Nat) : V × V :=
  (⟨(i/16)%16,Nat.mod_lt _ (by decide)⟩,⟨i%16,Nat.mod_lt _ (by decide)⟩)

def ident (a b : V) : Nat := 16*min a.val b.val + max a.val b.val

def force (c : Nat) : Nat := 16*(c/8)+(12-c%8)

def base (i : Nat) : Bool := C13Order43MotifModel.edge 1 (decode i).1 (decode i).2

def candidate (c i : Nat) : Bool :=
  let (a,b) := decode i
  let k := 8*a.val+(12-b.val)
  decide (a.val<b.val) && !base i && !(c<64 && i==force c) &&
    (decide (a.val<13 ∧ 13≤b.val) ||
      decide (c<64 ∧ b.val≤12 ∧ a.val+1<b.val ∧ a.val+(12-b.val)≤7 ∧ k/8+k%8≤c/8+c%8))

def domain (c : Nat) : List Nat := (List.range 256).filter (candidate c)

def cap (c : Nat) : Nat := if c=28 ∨ c=35 then 35 else 34

def Links (c a b : Nat) (x y : V) : Prop :=
  let e := ident x y
  base e=true ∨ (c<64 ∧ e=force c) ∨ e=a ∨ e=b

instance (c a b : Nat) (x y : V) : Decidable (Links c a b x y) := by
  unfold Links
  infer_instance

structure Rule where
  a : Nat
  b : Nat
  witness : List V

def Proves (c : Nat) (r : Rule) : Prop :=
  let w := r.witness
  w.Nodup ∧
    ((w.length=13 ∧ ∀ i : Fin 13, Links c r.a r.b
      (w.getD i.val 0) (w.getD (Erdos556.next i).val 0)) ∨
     (w.length=4 ∧ ∀ i j : Fin 4,i≠j → Links c r.a r.b (w.getD i.val 0) (w.getD j.val 0)))

instance (c : Nat) (r : Rule) : Decidable (Proves c r) := by
  unfold Proves
  infer_instance

def Live {n : Nat} (G : Graph n) (F : V ↪ Fin n) (i : Nat) : Prop :=
  relation G |>.Adj (F (decode i).1) (F (decode i).2)

private theorem identified (a b : V) :
    (decode (ident a b)).1.val = min a.val b.val ∧
    (decode (ident a b)).2.val = max a.val b.val := by
  unfold decode ident
  have upper := a.isLt
  have lower := b.isLt
  have m : max a.val b.val<16 := max_lt upper lower
  have q : min a.val b.val<16 := (Nat.min_le_left _ _).trans_lt upper
  constructor
  · change (16 * min a.val b.val + max a.val b.val)/16%16=_
    omega
  change (16 * min a.val b.val + max a.val b.val)%16=_
  omega

private theorem liveEdge {n : Nat} {G : Graph n} {F : V ↪ Fin n} {a b : V}
    (h : Live G F (ident a b)) : (relation G).Adj (F a) (F b) := by
  change (relation G).Adj (F (decode (ident a b)).1) (F (decode (ident a b)).2) at h
  obtain ⟨left,right⟩ := identified a b
  by_cases order : a.val≤b.val
  · rw [min_eq_left order] at left
    rw [max_eq_right order] at right
    rw [Fin.ext left,Fin.ext right] at h
    exact h
  have reverse := Nat.le_of_lt (Nat.lt_of_not_ge order)
  rw [min_eq_right reverse] at left
  rw [max_eq_left reverse] at right
  rw [Fin.ext left,Fin.ext right] at h
  exact (relation G).symmetric h

theorem noRule {n : Nat} {G : Graph n} {F : V ↪ Fin n} {c : Nat}
    (basic : ∀ i,base i=true → Live G F i)
    (forced : c<64 → Live G F (force c))
    (avoid : ¬G.ContainsCycle 13)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j → G.adj (f i) (f j)=true)
    {r : Rule} (ok : Proves c r) (liveA : Live G F r.a) (liveB : Live G F r.b) : False := by
  have live {x y : V} (h : Links c r.a r.b x y) : (relation G).Adj (F x) (F y) := by
    apply liveEdge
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

inductive Cover where
  | rows (groups : List (List Nat))
  | branch (i : Nat) (separate : List Nat) (take skip : Cover)

inductive RuleTree where
  | empty
  | node (r : Rule) (left right : RuleTree)

def RuleTree.all (test : Rule → Bool) : RuleTree → Bool
  | .empty => true
  | .node r left right => (test r && left.all test) && right.all test

def conflicts (rules : RuleTree) (a b : Nat) : Bool :=
  match rules with
  | .empty => false
  | .node r left right =>
    if min a b=r.a ∧ max a b=r.b then true
    else if min a b<r.a ∨ (min a b=r.a ∧ max a b<r.b) then conflicts left a b
    else conflicts right a b

private theorem sound {rules : RuleTree} {test : Rule→Bool} (checks : rules.all test=true)
    {a b : Nat} (hit : conflicts rules a b=true) :
    ∃ r : Rule, test r=true ∧ min a b=r.a ∧ max a b=r.b := by
  induction rules with
  | empty => contradiction
  | node r left right ihL ihR =>
    obtain ⟨both,rOk⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨ok,l⟩ := Bool.and_eq_true_iff.mp both
    unfold conflicts at hit
    split at hit
    · rename_i eq
      exact ⟨r,ok,eq⟩
    split at hit
    · exact ihL l hit
    exact ihR rOk hit

def Fits (rules : RuleTree) : List Nat → Nat → Cover → Bool
  | stock,k,.rows groups =>
    decide (groups.length≤k) &&
    stock.all (fun v=>groups.any (fun group=>group.contains v)) &&
    groups.all (fun group=>group.all (fun a=>group.all (fun b=>a==b || conflicts rules a b)))
  | stock,k,.branch i separate take skip =>
    decide (0<k) &&
    separate.all (conflicts rules i) &&
    Fits rules (stock.filter (fun b=>b != i && !(separate.contains b))) (k-1) take &&
    Fits rules (stock.filter (· != i)) k skip

theorem counts (rules : RuleTree) {real : Finset Nat}
    (consistent : ∀ a b,conflicts rules a b=true → a∈real → b∈real → False)
    (stock : List Nat) (k : Nat) (cover : Cover)
    (inside : ∀ a∈real,a∈stock) (checked : Fits rules stock k cover=true) :
    real.card≤k := by
  classical
  induction cover generalizing real stock k with
  | rows groups =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at checked
    have size := checked.1.1
    have all := checked.1.2
    have each (g : List Nat) (mem : g∈groups) : (real∩g.toFinset).card≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ra,ga⟩ := Finset.mem_inter.mp ha
      obtain ⟨rb,gb⟩ := Finset.mem_inter.mp hb
      have one := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked.2 g mem)
        a (List.mem_toFinset.mp ga)) b (List.mem_toFinset.mp gb)
      exact (Bool.or_eq_true_iff.mp one).elim beq_iff_eq.mp (fun hit=>(consistent _ _ hit ra rb).elim)
    have tally (groups : List (List Nat)) (every : ∀ g∈groups,(real∩g.toFinset).card≤1) :
        (groups.foldr (fun g S=>(real∩g.toFinset)∪S) ∅).card≤groups.length := by
      induction groups with
      | nil => simp
      | cons g R ih =>
        have a := every g (List.mem_cons_self)
        have b := ih (fun k hk=>every k (List.mem_cons_of_mem _ hk))
        have join := Finset.card_union_le (real∩g.toFinset) (R.foldr (fun g S=>(real∩g.toFinset)∪S) ∅)
        simp only [List.foldr_cons,List.length_cons]
        omega
    have sub : real⊆groups.foldr (fun g S=>(real∩g.toFinset)∪S) ∅ := by
      intro a ha
      obtain ⟨g,hg,ag⟩ := List.any_eq_true.mp (List.all_eq_true.mp all a (inside a ha))
      have inG : a∈real∩g.toFinset := Finset.mem_inter.mpr ⟨ha,List.mem_toFinset.mpr (List.contains_iff_mem.mp ag)⟩
      have member (G : List (List Nat)) (g : List Nat) (hg : g∈G)
          (hit : a∈real∩g.toFinset) :
          a∈G.foldr (fun g S=>(real∩g.toFinset)∪S) ∅ := by
        induction G with
        | nil => simp at hg
        | cons other rest ih =>
          rcases List.mem_cons.mp hg with rfl|seen
          · exact Finset.mem_union_left _ hit
          exact Finset.mem_union_right _ (ih seen)
      exact member groups g hg inG
    exact (Finset.card_le_card sub).trans ((tally groups each).trans size)
  | branch i separate take skip takeIH skipIH =>
    simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨pos,sep⟩,left⟩,right⟩ := checked
    by_cases yes : i∈real
    · have kept : ∀ a∈real.erase i,a∈stock.filter (fun b=>b != i && !(separate.contains b)) := by
        intro a ha
        obtain ⟨ne,atReal⟩ := Finset.mem_erase.mp ha
        have no : a∉separate := fun hit=>consistent _ _ (List.all_eq_true.mp sep a hit) yes atReal
        exact List.mem_filter.mpr ⟨inside a atReal,by simp [ne,no]⟩
      have count := takeIH (real:=real.erase i)
        (fun a b hit ra rb=>consistent a b hit (Finset.mem_of_mem_erase ra) (Finset.mem_of_mem_erase rb))
        _ _ kept left
      rw [Finset.card_erase_of_mem yes] at count
      omega
    exact skipIH consistent _ _ (fun a ha=>List.mem_filter.mpr ⟨inside a ha,by
      have ne : a≠i := fun eq=>yes (eq ▸ ha)
      simp [ne]⟩) right

def room (c : Nat) : Nat := cap c - (if c<64 then 18 else 17)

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
    obtain ⟨r,test,sameL,sameR⟩ := sound check.1 hit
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

end Erdos556External.C13Order47TriangleTwelveCoreCheck
