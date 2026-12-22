module
import all OddBelowUnion
import all OddBelowRich
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X : Finset (V m)}

theorem run (eq : m=17) (sym : ∀ x y,c x y=c y x)
    (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (QA : Returns c b W A) (QB : Returns c b W B)
    (size : W.card=36 ∨ W.card=37)
    (bounds : 50≤A.card ∧ 49≤B.card ∧ (A.card=51 ∨ (A.card=50 ∧ B.card=50 ∧ W.card=37)))
    (thirty : W.card=36→50≤B.card) (stock : W.card≤Z.card+1)
    (multi : Z.card<W.card→∃ u∈W,u∉Z ∧ (Double c b A u ∨ Double c b B u))
    (budget :
      let d := (missing (colourGraph c sym b)).edgeCountIn W.toList
      let s := (lit c b A B Z).card
      (W.card=36→Z.card=36→d≤58+s) ∧ (W.card=36→Z.card=35→d≤109+s) ∧
      (W.card=37→Z.card=37→d≤44+s) ∧ (W.card=37→Z.card=36→d≤94+s)) : False := by
  let G := colourGraph c sym b
  let M := missing G
  let d := M.edgeCountIn W.toList
  let H := lit c b A B Z
  let S := Z.filter (hits c b A)
  let T := Z.filter (hits c b B)
  let x := (W.filter (hits c b A)).card
  let y := (W.filter (hits c b B)).card
  change (W.card=36→Z.card=36→d≤58+H.card) ∧ (W.card=36→Z.card=35→d≤109+H.card) ∧
      (W.card=37→Z.card=37→d≤44+H.card) ∧ (W.card=37→Z.card=36→d≤94+H.card) at budget
  have z := Finset.card_le_card L.sub
  have h := Finset.card_le_card (show H⊆Z from Finset.filter_subset _ _)
  have exterior (xs : List (V m)) (nd : xs.Nodup) (n : 36≤xs.length) (t : xs.length≤38) :
      G.edgeCountIn xs≤Nat.choose (2*m) 2+Nat.choose (xs.length-2*m+1) 2 :=
    ExteriorStrictQuarter.source_exterior_bound (m:=m) (by omega) xs nd (by omega) (by omega) c sym b L.free
  have check : Nat.choose (2*m) 2=561 := by rw [eq];decide
  have g := exterior W.toList W.nodup_toList (by rw [Finset.length_toList];omega)
    (by rw [Finset.length_toList];omega)
  rw [check,Finset.length_toList] at g
  have part := edges_partition G W.toList W.nodup_toList
  rw [Finset.length_toList] at part
  change G.edgeCountIn W.toList+d=Nat.choose W.card 2 at part
  have cap : 66≤d ∧ (W.card=37→99≤d) := by
    rcases size with e|e
    · rw [e,show Nat.choose 36 2=630 by decide] at part
      rw [show W.card-2*m+1=3 by omega,show Nat.choose 3 2=3 by decide] at g
      omega
    rw [e,show Nat.choose 37 2=666 by decide] at part
    rw [show W.card-2*m+1=4 by omega,show Nat.choose 4 2=6 by decide] at g
    omega
  have options : (W.card=36 ∧ Z.card=36 ∧ d≤58+H.card) ∨
      (W.card=36 ∧ Z.card=35 ∧ d≤109+H.card) ∨
      (W.card=37 ∧ Z.card=36 ∧ d≤94+H.card) := by
    rcases size with e|e
    · by_cases high : Z.card=36
      · exact .inl ⟨e,high,budget.1 e high⟩
      have short : Z.card=35 := by clear budget cap;omega
      exact .inr (.inl ⟨e,short,budget.2.1 e short⟩)
    have high : Z.card≠37 := by
      intro n
      have bad := budget.2.2.1 e n
      have lower := cap.2 e
      clear budget cap
      omega
    have short : Z.card=36 := by clear budget cap;omega
    exact .inr (.inr ⟨e,short,budget.2.2.2 e short⟩)
  have z36 : Z.card=36→0<H.card := by
    intro n
    clear budget
    rcases options with ⟨_,a,b⟩|⟨_,a,b⟩|⟨w,a,b⟩
    · have := cap.1;omega
    · omega
    have := cap.2 w
    omega
  clear budget cap g
  have checkRow (v : V m) (hv : v∈A∪B) : G.degreeIn W.toList v+G.edgeCountIn W.toList≤571 := by
    have out : v∉W := fun k=>L.outside _ k hv
    have nd : (v::W.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,W.nodup_toList⟩
    have ex := exterior _ nd (by simp;omega) (by simp;omega)
    rw [check,List.length_cons,Finset.length_toList] at ex
    have le : Nat.choose (W.card+1-2*m+1) 2≤10 := by
      rcases (show W.card+1-2*m+1=4 ∨ W.card+1-2*m+1=5 by omega) with f|f <;> rw [f] <;> decide
    simp only [Graph.edgeCountIn] at ex
    omega
  have budgetAll : (W.card=36→d≤108+(x+y)) ∧ (W.card=37→d≤94+(x+y)) := by
    let C := (W.filter (hits c b A))∪(W.filter (hits c b B))
    have card : C.card≤x+y := Finset.card_union_le _ _
    have mark (u : V m) (hu : u∈W) (e : hits c b A u ∨ hits c b B u) : u∈C :=
      e.elim (fun k=>Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,k⟩))
        (fun k=>Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,k⟩))
    have sub : H⊆C := fun _ k=>mark _ (L.sub (Finset.mem_filter.mp k).1) (Finset.mem_filter.mp k).2
    have le := Finset.card_le_card sub
    by_cases same : W.card=Z.card
    · rcases options with a|a|a <;> constructor <;> intro <;> omega
    obtain ⟨u,hu,rare,q⟩ := multi (by omega)
    have mem : u∈C := by
      apply mark _ hu
      rcases q with q|q
      · obtain ⟨t,ht,e,_⟩ := q u
        exact .inl ⟨_,ht,e⟩
      obtain ⟨t,ht,e,_⟩ := q u
      exact .inr ⟨_,ht,e⟩
    have extra := Finset.card_le_card (Finset.insert_subset mem sub)
    have absent : u∉H := fun k=>rare (Finset.mem_filter.mp k).1
    rw [Finset.card_insert_of_notMem absent] at extra
    rcases options with a|a|a <;> constructor <;> intro <;> omega
  have low : W.card=37→Z.card=36 := by clear budgetAll;omega
  have dCap : Z.card=36→d≤95+H.card := by clear budgetAll;omega
  have edge : Z.card=36→572≤G.edgeCountIn W.toList+H.card := by
    clear dCap z36 budgetAll low
    intro n
    rcases size with k|k
    · rw [k,show Nat.choose 36 2=630 by decide] at part
      omega
    rw [k,show Nat.choose 37 2=666 by decide] at part
    omega
  have oneA (same : H=S) (w : 50≤B.card ∨ (49≤B.card ∧ ∃ u∈W,u∉Z ∧ Double c b A u))
      (n : Z.card=36) : False := by
    have cardEq := congrArg Finset.card same
    have charge := dCap n
    have positive := z36 n
    clear dCap z36 options budgetAll low
    refine one_shore eq sym R QA w (by omega) (by omega) n (by change d≤95+S.card;omega) ?_ ?_
    · intro v hv
      have old := checkRow _ (Finset.mem_union_left _ hv)
      have f := edge n
      change G.degreeIn W.toList v<S.card
      omega
    exact Finset.card_pos.mp (show 0<S.card by omega)
  have oneB (same : H=T) (n : Z.card=36) : False := by
    have cardEq := congrArg Finset.card same
    have charge := dCap n
    have positive := z36 n
    clear dCap z36 options budgetAll low
    refine one_shore eq sym L QB (.inl bounds.1) (by omega) (by omega) n
      (by change d≤95+T.card;omega) ?_ ?_
    · intro v hv
      have old := checkRow _ (Finset.mem_union_right _ hv)
      have f := edge n
      change G.degreeIn W.toList v<T.card
      omega
    exact Finset.card_pos.mp (show 0<T.card by omega)
  have onlyA (none : ∀ w∈Z,¬hits c b B w) : H=S := by
    ext u
    simp only [H,S,lit,Finset.mem_filter]
    exact ⟨fun a=>⟨a.1,a.2.resolve_right (none _ a.1)⟩,fun a=>⟨a.1,.inl a.2⟩⟩
  have onlyB (none : ∀ w∈Z,¬hits c b A w) : H=T := by
    ext u
    simp only [H,T,lit,Finset.mem_filter]
    exact ⟨fun a=>⟨a.1,a.2.resolve_left (none _ a.1)⟩,fun a=>⟨a.1,.inr a.2⟩⟩
  rcases bounds.2.2 with big|⟨a,d',n⟩
  · have none (w : V m) (hw : w∈W) (k : hits c b B w) : False :=
      rich eq sym L (by omega) (by omega) size stock _ hw k budgetAll
    clear budgetAll dCap z36
    have same := onlyA (fun _ hw=>none _ (L.sub hw))
    have cardEq := congrArg Finset.card same
    have has : S.Nonempty := by
      by_contra absent
      exact recruit L (by omega) (by omega) (by omega)
        (fun _ h k=>absent ⟨_,Finset.mem_filter.mpr ⟨h,k⟩⟩) (fun _ h=>none _ (L.sub h))
    by_cases complete : W.card=Z.card
    · exact oneA same (.inl (by omega)) (by omega)
    obtain ⟨u,hu,rare,q⟩ := multi (by omega)
    have full : Double c b A u := q.resolve_right (fun e=>by
      obtain ⟨t,ht,h,_⟩ := e u
      exact none _ hu ⟨_,ht,h⟩)
    rcases size with s|s
    · exact small_duo eq sym R QA (by omega) (by omega) s (by omega) _ hu rare full
        has (by change d≤109+S.card;omega)
    exact oneA same (.inr ⟨by omega,_,hu,rare,full⟩) (low s)
  obtain ⟨u,hu,rare,q⟩ := multi (by omega)
  have bound : d≤131 := by have := dCap (low n);omega
  rcases q with q|q
  · exact oneB (onlyB (no_duo eq sym R QA (by omega) (by omega) n (low n) _ hu rare q bound)) (low n)
  exact oneA (onlyA (no_duo eq sym L QB (by omega) (by omega) n (low n) _ hu rare q bound))
    (.inl (by omega)) (low n)

#print axioms run
end Erdos556External.OddBelow
