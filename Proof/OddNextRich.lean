module
import all OddNextTax
import all OddNextClosure
namespace Erdos556External.OddNext
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open OddBelow (sparse_sum sum_le)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X Y U R : Finset (V m)}

theorem inner_cap (M : Graph (8*m+1)) (size : W.card=33)
    (sub : U⊆X) (inX : X⊆W) (nU : U.card=12) (nX : X.card≤14)
    (blocked : ∀ x∈U,∀ y∈X,x≠y→M.Adj x y)
    (cost : M.edgeCountIn W.toList≤90) (tight : X.card=13→M.edgeCountIn W.toList≤88)
    (small : X.card=12→∀ x∈X,∀ w∈W,w∉X→¬M.Adj x w) :
    ∀ x∈X,M.degreeIn W.toList x≤22 := by
  let f := M.degreeIn W.toList
  have cardLe := Finset.card_le_card sub
  have low (u : V m) (hu : u∈U) : X.card-1≤f u := by
    rw [←Finset.card_erase_of_mem (sub hu)]
    exact row M _ ((Finset.erase_subset _ _).trans inX)
      (fun _ h=>blocked _ hu _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1.symm)
  have base (x : V m) (h : x∈X) (out : x∉U) : 12≤f x := by
    rw [←nU]
    exact row M _ (sub.trans inX) (fun _ k=>M.symmetric (blocked _ k _ h (fun e=>out (e ▸ k))))
  intro x hx
  change f x≤22
  by_cases little : X.card=12
  · unfold f
    rw [degree_card]
    have get : W.filter (M.Adj x)⊆X := fun w hw=>by
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hw
      exact Classical.byContradiction (fun k=>small little x hx w h k e)
    exact (Finset.card_le_card get).trans (by omega)
  have total := sum_le M inX
  change (∑ x∈X,f x)≤M.edgeCountIn W.toList+Nat.choose X.card 2 at total
  rw [←Finset.add_sum_erase _ f hx] at total
  have k : U.erase x⊆X.erase x := Finset.erase_subset_erase _ sub
  have more : 11≤(U.erase x).card := by
    by_cases h : x∈U
    · rw [Finset.card_erase_of_mem h,nU]
    rw [Finset.erase_eq_of_notMem h,nU];decide
  have p := sparse_sum _ _ f k (X.card-1) 12
    (fun _ h=>low _ (Finset.mem_of_mem_erase h)) (by
      intro u h
      obtain ⟨e,k⟩ := Finset.mem_sdiff.mp h
      exact base _ (Finset.mem_of_mem_erase e) (fun a=>k (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp e).1,a⟩)))
  rw [Finset.card_erase_of_mem hx] at p
  have pay := (Nat.add_le_add (Nat.le_refl (f x)) p).trans total
  rcases (show X.card=13 ∨ X.card=14 by omega) with n|n
  · rw [n,show Nat.choose 13 2=78 by decide] at total
    rw [n,show Nat.choose 13 2=78 by decide] at pay
    omega
  rw [n,show Nat.choose 14 2=91 by decide] at total
  rw [n,show Nat.choose 14 2=91 by decide] at pay
  omega

theorem rich (eq : m=16) (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (wide : 3*m≤A.card) (large : 2*m+5≤B.card) (size : W.card=34 ∨ W.card=35)
    (stock : W.card≤Z.card+1)
    (v : V m) (hv : v∈W) (touch : hits c b B v)
    (budget : let t := (W.filter (hits c b A)).card+(W.filter (hits c b B)).card
              let d := (missing (colourGraph c sym b)).edgeCountIn W.toList
              (W.card=34→d≤94+t) ∧ (W.card=35→d≤81+t)) : False := by
  let G := colourGraph c sym b
  let M := missing G
  let X := W.filter (hits c b A)
  let Y := W.filter (hits c b B)
  let R := W \ (X∪Y)
  let d := M.edgeCountIn W.toList
  change (W.card=34→d≤94+(X.card+Y.card)) ∧ (W.card=35→d≤81+(X.card+Y.card)) at budget
  have inX : X⊆W := Finset.filter_subset _ _
  have inY : Y⊆W := Finset.filter_subset _ _
  have inR : R⊆W := Finset.sdiff_subset
  have getX (x : V m) (h : x∈X) : hits c b A x := (Finset.mem_filter.mp h).2
  have getY (y : V m) (h : y∈Y) : hits c b B y := (Finset.mem_filter.mp h).2
  have sep : Disjoint X Y := Finset.disjoint_left.mpr
    (fun _ h k=>L.only _ (inY k) (getY _ k) (getX _ h))
  have out : Disjoint (X∪Y) R := Finset.disjoint_left.mpr
    (fun _ h k=>(Finset.mem_sdiff.mp k).2 h)
  have count : X.card+Y.card+R.card=W.card := by
    rw [←Finset.card_union_of_disjoint sep,←Finset.card_union_of_disjoint out]
    have e : X∪Y∪R=W := Finset.union_sdiff_of_subset (Finset.union_subset inX inY)
    rw [e]
  have vY : v∈Y := Finset.mem_filter.mpr ⟨hv,touch⟩
  have yLo := Finset.card_pos.mpr (show Y.Nonempty from ⟨_,vY⟩)
  obtain ⟨P,subP,nP,indP,hitsP⟩ := force_adj L wide large v hv touch
  obtain ⟨U,subU,nU⟩ := Finset.exists_subset_card_eq (show 12≤P.card by omega)
  have into : P⊆X := fun _ h=>Finset.mem_filter.mpr ⟨L.sub (subP h),(hitsP _ h).1⟩
  have sub := subU.trans into
  have xLo := Finset.card_le_card into
  have yHi : Y.card≤6 := low_six sym L (by omega)
    (by change d≤128;omega) (sub.trans inX) nU inY
    (fun _ h _ k=>indP _ (subU h) _ (subU k)) (fun _ h=>getX _ (sub h)) getY
  have off (w : V m) (hw : w∈W) (k : w∉X) := empty_row eq L wide large
    (by omega) yHi w hw (fun a=>k (Finset.mem_filter.mpr ⟨hw,a⟩))
  have banned (y : V m) (hy : y∈Y) (w : V m) (hw : w∈R) : M.Adj y w := by
    have z := (Finset.mem_sdiff.mp hw).2
    have ne : y≠w := fun e=>z (Finset.mem_union_right _ (e ▸ hy))
    exact ⟨ne,fun e=>(off _ (inR hw) (fun a=>z (Finset.mem_union_left _ a))).1
      _ (inY hy) (getY _ hy) ne e.2⟩
  have no (x : V m) (hx : x∈X) : v≠x := fun e=>L.only _ hv touch (e.symm ▸ getX _ hx)
  have blocked (x : V m) (hx : x∈U) (y : V m) (hy : y∈X) (ne : x≠y) : M.Adj x y := by
    have e := (hitsP _ (subU hx)).2
    exact ⟨ne,fun h=>L.avoid _ hv touch _ (inX (sub hx)) _ (inX hy) (no _ (sub hx))
      (no _ hy) ne ((sym v x).trans e) (getX _ hy) h.2⟩
  have charges := tax M inX inY inR sub nU sep out blocked banned
  obtain ⟨n,y,x,two⟩ := numbers size count (by omega) (by omega) yLo yHi
    (d:=d) (by constructor <;> intro <;> omega) charges
  let T := W.erase v
  have nT : T.card=33 := by unfold T;rw [Finset.card_erase_of_mem hv,n]
  have xT : X⊆T := fun _ h=>Finset.mem_erase.mpr ⟨(no _ h).symm,inX h⟩
  have rT : R⊆T := fun _ h=>Finset.mem_erase.mpr
    ⟨fun e=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (e.symm ▸ vY)),inR h⟩
  have peeled : M.degreeIn T.toList v+M.edgeCountIn T.toList=d := peel_out M W v hv
  have charge : R.card≤M.degreeIn T.toList v := row M _ rT (banned _ vY)
  have cost : M.edgeCountIn T.toList≤90 := by omega
  have tight : X.card=13→M.edgeCountIn T.toList≤88 := by omega
  have inner (u : V m) (hu : u∈U) : 11≤M.degreeIn T.toList u := by
    rw [show 11=(U.erase u).card by rw [Finset.card_erase_of_mem hu,nU]]
    refine row M _ ((Finset.erase_subset _ _).trans (sub.trans xT)) ?_
    exact fun _ h=>blocked _ hu _ (sub (Finset.mem_of_mem_erase h)) (Finset.mem_erase.mp h).1.symm
  refine hamilton sym L.free eq T nT ?_ (bad_count M (sub.trans xT) nU cost inner)
  have active (w : V m) (hw : w∈T) (e : w∉X) :
      ∃ S : Finset (V m),S⊆X ∧ 12≤S.card ∧ ∀ u∈S,G.Adj u w :=
    (off _ (Finset.mem_of_mem_erase hw) e).2
  have small (s : X.card=12) (u : V m) (hu : u∈X) (w : V m) (hw : w∈T) (k : w∉X) :
      ¬M.Adj u w := by
    obtain ⟨S,subS,nS,all⟩ := active _ hw k
    have same : S=X := Finset.eq_of_subset_of_card_le subS (by omega)
    exact fun h=>h.2 (all _ (same.symm ▸ hu))
  intro w hw
  by_cases e : w∈X
  · exact inner_cap M nT sub xT nU (by omega) blocked cost tight small w e
  obtain ⟨S,subS,nS,all⟩ := active _ hw e
  have high : S.card≤G.degreeIn T.toList w := row G _ (subS.trans xT)
    (fun _ h=>G.symmetric (all _ h))
  have total := degrees_partition G T.toList w
  have bound := List.countP_le_length (l:=T.toList) (p:=fun y=>decide (w≠y))
  rw [Finset.length_toList,nT] at bound
  change M.degreeIn T.toList w≤22
  change G.degreeIn T.toList w+M.degreeIn T.toList w=_ at total
  have final := total.le.trans bound
  omega

#print axioms rich
end Erdos556External.OddNext
