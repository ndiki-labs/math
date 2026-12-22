module
import all Odd32FanPairBudget
import all Odd32FanCarriers

namespace Erdos556External.C18CycleBlock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

abbrev Label (q w : Nat) := Fin q × Fin w
abbrev Pattern (q : Nat) := Fin q → Fin q → Nat

def Forbidden {q : Nat} (w : Nat) (tab : Pattern q) (a b : Fin q) (d : Nat) : Prop :=
  (d=1 ∧ a=b) ∨ (1≤d ∧ d<w ∧ a≠b ∧ (tab (min a b) (max a b)).testBit d=true)

instance {q : Nat} (w : Nat) (tab : Pattern q) (a b : Fin q) (d : Nat) :
    Decidable (Forbidden w tab a b d) := by
  unfold Forbidden
  infer_instance

def near {q w : Nat} (tab : Pattern q) (a b : Label q w) : Bool :=
  let gap := (a.2.val-b.2.val)+(b.2.val-a.2.val)
  decide (¬Forbidden w tab a.1 b.1 gap)

def rank {q w : Nat} (z : Label q w) : Nat := 8*z.1.val+z.2.val
def labels (q w : Nat) : List (Label q w) :=
  (List.finRange q).flatMap (fun a=>(List.finRange w).map (fun j=>(a,j)))

def canChoose {q w : Nat} (tab : Pattern q) : Nat → List (Label q w) → Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose tab k (L.filter (fun b=>decide (rank a<rank b) && near tab a b)))

private theorem choose_of_finset {q w : Nat} (wHi : w≤8) (tab : Pattern q)
    (k : Nat) (D : Finset (Label q w)) (L : List (Label q w)) (count : D.card=k)
    (subset : ∀ a∈D,a∈L) (all : ∀ a∈D,∀ b∈D,a≠b → near tab a b=true) :
    canChoose tab k L=true := by
  induction k generalizing D L with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,ha,small⟩ := D.exists_min_image rank (Finset.card_pos.mp (by omega))
    unfold canChoose
    apply List.any_eq_true.mpr
    refine ⟨a,subset a ha,ih (D.erase a) _ ?_ ?_ ?_⟩
    · rw [Finset.card_erase_of_mem ha,count,Nat.add_sub_cancel]
    · intro b hb
      obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hb
      have lt : rank a<rank b := by
        apply lt_of_le_of_ne (small b inside)
        intro eq
        unfold rank at eq
        have := a.2.isLt
        have := b.2.isLt
        exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      exact List.mem_filter.mpr ⟨subset b inside,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,all a ha b inside ne.symm⟩⟩
    intro u hu v hv ne
    exact all u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) ne

theorem bound {V : Type u} {p q w cap : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : p<2*w) (W : Fin q→V)
    (wLo : 2≤w) (wHi : w≤8) (tab : Pattern q)
    (table : canChoose tab (cap+1) (labels q w)=false)
    (restricted : ∀ (a b : Fin q) (i j : Fin (p+1)),i.val < j.val →
      Forbidden w tab a b (j.val-i.val) →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin q,contacts P (W r))≤2*cap := by
  classical
  let D := (Finset.univ : Finset (Fin q×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let group (u : Fin q×Fin (p+1)) : Fin 2 := if u.2.val<w then 0 else 1
  let inGroup (g : Fin 2) := D.filter (fun a=>group a=g)
  let col (i : Fin (p+1)) : Fin w :=
    if h:i.val<w then ⟨i.val,h⟩ else ⟨i.val-w,by have := i.isLt;omega⟩
  let place (a : Fin q×Fin (p+1)) : Label q w := (a.1,col a.2)
  have fibre (g : Fin 2) : (inGroup g).card≤cap := by
    have inside {a} (member : a∈inGroup g) :
        (g=0 ∧ (col a.2).val=a.2.val) ∨ (g=1 ∧ (col a.2).val+w=a.2.val) := by
      have eq := (Finset.mem_filter.mp member).2
      change group a=g at eq
      rw [←eq]
      by_cases h : a.2.val<w
      · left; simp [group,col,h]
      right; simp [group,col,h,Nat.sub_add_cancel (le_of_not_gt h)]
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin q×Fin (p+1))) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : Label q w=>z.1) eq
      have index : (col a.2).val=(col b.2).val := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have pairs (a b : Fin q×Fin (p+1)) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        near tab (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold near
      apply decide_eq_true
      intro bad
      change Forbidden w tab a.1 b.1
        (((col a.2).val-(col b.2).val)+((col b.2).val-(col a.2).val)) at bad
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show ((col a.2).val-(col b.2).val)+((col b.2).val-(col a.2).val)=b.2.val-a.2.val by omega] at bad
        exact restricted _ _ _ _ earlier bad ⟨hasEdge ha,hasEdge hb⟩
      · have eq : a.2=b.2 := Fin.ext same
        simp [eq,Forbidden] at bad
      rw [show ((col a.2).val-(col b.2).val)+((col b.2).val-(col a.2).val)=a.2.val-b.2.val by omega] at bad
      have reverse : Forbidden w tab b.1 a.1 (a.2.val-b.2.val) := by
        rcases bad with ⟨one,e⟩|⟨lo,hi,ne,ok⟩
        · exact Or.inl ⟨one,e.symm⟩
        refine Or.inr ⟨lo,hi,Ne.symm ne,?_⟩
        rwa [min_comm b.1 a.1,max_comm b.1 a.1]
      exact restricted _ _ _ _ later reverse ⟨hasEdge hb,hasEdge ha⟩
    rw [←Finset.card_image_of_injOn placeOnce]
    by_contra! extra
    obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=cap+1) (s:=(inGroup g).image place) extra
    have all (x) (hx : x∈F) (y) (hy : y∈F) (_ : x≠y) : near tab x y=true := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (sub hx)
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (sub hy)
      exact pairs a b ha hb
    have covers (a : Label q w) (_ : a∈F) : a∈labels q w := by
      apply List.mem_flatMap.mpr
      exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
    have yes := choose_of_finset wHi tab (cap+1) F _ count covers all
    rw [table] at yes
    contradiction
  have count : D.card≤2*cap := by
    have partition : D.card=∑ g : Fin 2,(inGroup g).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [partition]
    calc
      _≤∑ _ : Fin 2,cap := Finset.sum_le_sum (fun g _=>fibre g)
      _=2*cap := by simp
  let E := Σ r : Fin q, {i : Fin (p+1) // G.Adj (W r) (P.vertex i)}
  let rearrange : E ≃ {x : Fin q×Fin (p+1) // G.Adj (W x.1) (P.vertex x.2)} :=
    ⟨fun x=>⟨(x.1,x.2.val),x.2.property⟩,fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,
     fun _=>rfl,fun _=>rfl⟩
  have countExact : Fintype.card E=D.card :=
    (Fintype.card_congr rearrange).trans (Fintype.card_subtype _)
  rw [←countExact,Fintype.card_sigma] at count
  exact count

#print axioms bound
end Erdos556External.C18CycleBlock
