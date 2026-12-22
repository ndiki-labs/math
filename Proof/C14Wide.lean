module
import all C16RingPressure

namespace Erdos556External.C14Wide
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open ShortExteriorSplice (ExtendsBy)
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

def number {q w : Nat} (z : Label q w) : Nat := 2192310488446909682974634464004437166924441021638312742526888786709542646377061267224215705920712226156981288 >>> (6*(12*z.1.val+z.2.val)) &&& 63
def choices (q w : Nat) : List (Label q w) :=
  (List.finRange q).flatMap (fun a=>(List.finRange w).map (fun j=>(a,j)))

def search {q w : Nat} (tab : Pattern q) : Nat → List (Label q w) → Bool
  | 0,_ => true
  | k+1,L => decide (k+1≤L.length) && L.any (fun a=>search tab k (L.filter (fun b=>decide (number a<number b) && near tab a b)))

private theorem injective : ∀ a b : Label 5 12,number a=number b→a=b := by decide +kernel
private theorem choose_of_finset (tab : Pattern 5)
    (k : Nat) (D : Finset (Label 5 12)) (L : List (Label 5 12)) (count : D.card=k)
    (subset : ∀ a∈D,a∈L) (all : ∀ a∈D,∀ b∈D,a≠b → near tab a b=true) :
    search tab k L=true := by
  induction k generalizing D L with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,ha,small⟩ := D.exists_min_image number (Finset.card_pos.mp (by omega))
    unfold search
    apply Bool.and_eq_true_iff.mpr
    have sub : D⊆L.toFinset := fun a h=>List.mem_toFinset.mpr (subset a h)
    have lim := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
    refine ⟨decide_eq_true (by omega),?_⟩
    apply List.any_eq_true.mpr
    refine ⟨a,subset a ha,ih (D.erase a) _ ?_ ?_ ?_⟩
    · rw [Finset.card_erase_of_mem ha,count,Nat.add_sub_cancel]
    · intro b hb
      obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hb
      have lt : number a<number b := by
        apply lt_of_le_of_ne (small b inside)
        intro eq
        exact ne (injective _ _ eq.symm)
      exact List.mem_filter.mpr ⟨subset b inside,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,all a ha b inside ne.symm⟩⟩
    intro u hu v hv ne
    exact all u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) ne


theorem block {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12) (W : Fin 5→V)
    (tab : Pattern 5) (table : search tab 14 (choices 5 12)=false)
    (restricted : ∀ (a b : Fin 5) (i j : Fin 12),i.val < j.val →
      Forbidden 12 tab a b (j.val-i.val) →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 5,contacts P (W r))≤13 := by
  classical
  let D := (Finset.univ : Finset (Label 5 12)).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  have bound : D.card≤13 := by
    by_contra! extra
    obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=14) (s:=D) extra
    have all (x) (hx : x∈F) (y) (hy : y∈F) (_ : x≠y) : near tab x y=true := by
      have a := (Finset.mem_filter.mp (sub hx)).2
      have b := (Finset.mem_filter.mp (sub hy)).2
      unfold near
      apply decide_eq_true
      intro bad
      change Forbidden 12 tab x.1 y.1 ((x.2.val-y.2.val)+(y.2.val-x.2.val)) at bad
      rcases lt_trichotomy x.2.val y.2.val with earlier|same|later
      · rw [show (x.2.val-y.2.val)+(y.2.val-x.2.val)=y.2.val-x.2.val by omega] at bad
        exact restricted _ _ _ _ earlier bad ⟨a,b⟩
      · simp [same,Forbidden] at bad
      rw [show (x.2.val-y.2.val)+(y.2.val-x.2.val)=x.2.val-y.2.val by omega] at bad
      have flip : Forbidden 12 tab y.1 x.1 (x.2.val-y.2.val) := by
        rcases bad with ⟨one,e⟩|⟨lo,hi,ne,ok⟩
        · exact Or.inl ⟨one,e.symm⟩
        refine Or.inr ⟨lo,hi,Ne.symm ne,?_⟩
        rwa [min_comm y.1 x.1,max_comm y.1 x.1]
      exact restricted _ _ _ _ later flip ⟨b,a⟩
    have covers (a : Label 5 12) (_ : a∈F) : a∈choices 5 12 := by
      apply List.mem_flatMap.mpr
      exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
    have yes := choose_of_finset tab 14 F _ count covers all
    rw [table] at yes
    contradiction
  let E := Σ r : Fin 5, {i : Fin 12 // G.Adj (W r) (P.vertex i)}
  let rearrange : E ≃ {x : Label 5 12 // G.Adj (W x.1) (P.vertex x.2)} :=
    ⟨fun x=>⟨(x.1,x.2.val),x.2.property⟩,fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,
     fun _=>rfl,fun _=>rfl⟩
  have countExact : Fintype.card E=D.card :=
    (Fintype.card_congr rearrange).trans (Fintype.card_subtype _)
  rw [←countExact,Fintype.card_sigma] at bound
  exact bound

theorem restrict {V : Type u} {n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj 12) (absent : ¬Extends P) (noGrowth : ¬ExtendsBy P 2)
    (v : Fin (n+1)→V) (once : Function.Injective v)
    (outside : ∀ i j,P.vertex i≠v j)
    (present : Links n) (known : ∀ i j,present i j=true→G.Adj (v i) (v j))
    (take : Fin 5→Fin (n+1))
    (tab : Pattern 5) (table : search tab 14 (choices 5 12)=false)
    (data : Fin 5→Fin 5→Fin 12→Segment) (cert : Certified 2 present take tab data) :
    (∑ r : Fin 5,contacts P (v (take r)))≤13 := by
  apply block G P (fun r=>v (take r)) tab table
  intro a b i j before barred hits
  have sane : j.val-i.val<12 := by
    rcases barred with h|h <;> omega
  by_cases same : a=b
  · subst b
    have adjacent : j.val=i.val+1 := by
      rcases barred with h|h
      · omega
      exact (h.2.2.1 rfl).elim
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
      (v (take a)) (fun k=>outside k (take a)) i j adjacent.symm hits.1 hits.2)
  let d : Fin 12 := ⟨j.val-i.val,sane⟩
  let R := data a b d
  obtain ⟨positive,lower,higher,start,finish,injective,edges⟩ := cert a b d same barred
  let T : Path G.Adj (R.length+1) :=
    ⟨fun i=>v (R.atIndex n i.val),once.comp injective,fun t=>known _ _ (edges t)⟩
  have enter : G.Adj (P.vertex i) (T.vertex 0) := by
    change G.Adj (P.vertex i) (v (R.atIndex n 0))
    rw [start]
    exact hits.1.symm
  have leave : G.Adj (T.vertex (Fin.last R.length)) (P.vertex j) := by
    change G.Adj (v (R.atIndex n R.length)) (P.vertex j)
    rw [finish]
    exact hits.2
  have out (k : Fin 12) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := outside k _
  exact noGrowth (C16FanGrowth.bridge P T out i j before
    (by change R.length+2≤j.val-i.val+2 at lower;omega)
    (by change j.val-i.val≤R.length+1 at higher;omega) enter leave)


#print axioms restrict
end Erdos556External.C14Wide
