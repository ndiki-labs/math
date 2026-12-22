module
import all OddSmallCeiling

namespace Erdos556External.OddLower
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z : Finset (V m)}

theorem degree_card (G : Graph (8*m+1)) (T : Finset (V m)) (v : V m) :
    G.degreeIn T.toList v = (T.filter (G.Adj v)).card := by
  have e := T.nodup_toList.card_eq_countP (P:=G.Adj v)
  rw [Finset.toList_toFinset] at e
  exact e.symm

theorem row (G : Graph (8*m+1)) {U T : Finset (V m)} (v : V m) (sub : T⊆U)
    (all : ∀ w∈T,G.Adj v w) : T.card≤G.degreeIn U.toList v := by
  rw [degree_card]
  exact Finset.card_le_card (fun w hw=>Finset.mem_filter.mpr ⟨sub hw,all _ hw⟩)

theorem rows (G : Graph (8*m+1)) {W X Y : Finset (V m)} {a d : Nat}
    (left : X⊆W) (right : Y⊆W) (sep : Disjoint X Y)
    (L : ∀ x∈X,a≤G.degreeIn W.toList x) (R : ∀ y∈Y,d≤G.degreeIn W.toList y) :
    X.card*a+Y.card*d≤2*G.edgeCountIn W.toList := by
  have total := G.degree_sum W.toList
  rw [←List.sum_toFinset _ W.nodup_toList,Finset.toList_toFinset] at total
  let f := G.degreeIn W.toList
  have sum (U : Finset (V m)) {k : Nat} (bound : ∀ x∈U,k≤f x) : U.card*k≤∑ x∈U,f x := by
    simpa only [Finset.sum_const,smul_eq_mul] using (Finset.sum_le_sum bound :
       (∑ _∈U,k)≤∑ x∈U,f x)
  have all := Nat.add_le_add (sum X L) (sum Y R)
  rw [←Finset.sum_union sep] at all
  exact all.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset left right)
    (fun _ _ _ =>Nat.zero_le _)).trans total.le)

theorem single (G : Graph (8*m+1)) {W X : Finset (V m)} {a : Nat}
    (left : X⊆W) (L : ∀ x∈X,a≤G.degreeIn W.toList x) :
    X.card*a≤2*G.edgeCountIn W.toList := by
  simpa using rows G (Y:=∅) (d:=0) left (Finset.empty_subset _) (by simp) L (by simp)

theorem pair (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (v u : V m) (hv : v∈W) (hu : u∈W) (ev : hits c b B v) (eu : hits c b A u) :
    W.card≤(missing (colourGraph c sym b)).degreeIn W.toList v+
      (missing (colourGraph c sym b)).degreeIn W.toList u+2 := by
  have uv : u≠v := fun e=>L.only v hv ev (e ▸ eu)
  let G := missing (colourGraph c sym b)
  let X := W.filter (G.Adj v)
  let Y := W.filter (G.Adj u)
  have cover : W⊆insert v (insert u (X∪Y)) := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_union]
    by_cases a : w=u
    · exact .inr (.inl a)
    by_cases d : w=v
    · exact .inl d
    refine .inr (.inr ?_)
    by_cases edge : c v w=b
    · refine .inr (Finset.mem_filter.mpr ⟨hw,(Ne.symm a),fun present=>?_⟩)
      exact L.avoid v hv ev w hw u hu (Ne.symm d) uv.symm a edge eu ((sym w u).trans present.2)
    exact .inl (Finset.mem_filter.mpr ⟨hw,(Ne.symm d),fun present=>edge present.2⟩)
  have h := Finset.card_le_card cover
  have h₁ := Finset.card_insert_le v (insert u (X∪Y))
  have h₂ := Finset.card_insert_le u (X∪Y)
  have h₃ := Finset.card_union_le X Y
  rw [degree_card,degree_card]
  change W.card≤X.card+Y.card+2
  omega

noncomputable def lit (c : Col m) (b : Fin 3) (A B Z : Finset (V m)) :=
  Z.filter fun w=>hits c b A w ∨ hits c b B w

theorem crowded (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (size : 38≤W.card) (cost : (missing (colourGraph c sym b)).edgeCountIn W.toList≤119)
    (bound : ∀ x∈B,(colourGraph c sym b).degreeIn W.toList x+21≤(lit c b A B Z).card)
    (v : V m) (hv : v∈W) (ev : hits c b B v)
    (small : (missing (colourGraph c sym b)).degreeIn W.toList v≤9) : False := by
  let G := colourGraph c sym b
  let M := missing G
  obtain ⟨x,hx,edge⟩ := ev
  let S := lit c b A B Z
  let T := W.filter fun w=>27≤M.degreeIn W.toList w
  let R := W.filter (M.Adj v)
  let H := W.filter (G.Adj x)
  have cover : S⊆H∪R∪T := by
    intro w hw
    have hw' : w∈Z ∧ (hits c b A w ∨ hits c b B w) := Finset.mem_filter.mp hw
    have inside := L.sub hw'.1
    rcases hw'.2 with e|⟨y,hy,f⟩
    · have h := pair sym L v w hv inside ⟨x,hx,edge⟩ e
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside,by unfold M G;omega⟩)
    refine Finset.mem_union_left _ ?_
    have ne : x≠w := fun e=>L.outside w inside (Finset.mem_union_right _ (e ▸ hx))
    by_cases xy : x=y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨inside,ne,(sym x w).trans (xy.symm ▸ f)⟩)
    have vw : v≠w := by
      intro eq
      subst w
      exact xy (L.simple _ hw'.1 _ (Finset.mem_union_right _ hx)
        _ (Finset.mem_union_right _ hy) edge f)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨inside,vw,fun a=>xy (L.agree _ hv _ inside vw a.2 _ hx _ hy edge f)⟩)
  have count := Finset.card_le_card cover
  have h := Finset.card_union_le (H∪R) T
  have r := Finset.card_union_le H R
  have high : H.card+21≤S.card := by
    have tmp := bound _ hx
    rwa [degree_card] at tmp
  have low : R.card≤9 := by rwa [degree_card] at small
  have mass : T.card*27≤2*M.edgeCountIn W.toList :=
    single M (Finset.filter_subset _ _) (fun _ hw=>(Finset.mem_filter.mp hw).2)
  change M.edgeCountIn W.toList≤119 at cost
  omega

theorem bright (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (size : 38≤W.card) (cost : (missing (colourGraph c sym b)).edgeCountIn W.toList≤119)
    (bound : ∀ x∈A∪B,(colourGraph c sym b).degreeIn W.toList x+21≤(lit c b A B Z).card)
    (many : 25≤(lit c b A B Z).card) : False := by
  let M := missing (colourGraph c sym b)
  let S := lit c b A B Z
  have sub : S⊆W := (Finset.filter_subset _ _).trans L.sub
  have all (v : V m) (hv : v∈S) : 10≤M.degreeIn W.toList v := by
    by_contra! low
    have cheap : M.degreeIn W.toList v≤9 := by omega
    have h : v∈Z ∧ (hits c b A v ∨ hits c b B v) := Finset.mem_filter.mp hv
    rcases h.2 with touch|touch
    · have eq : lit c b B A Z=lit c b A B Z := by simp [lit,or_comm]
      exact crowded sym R size cost (fun x hx=>eq.symm ▸ bound _ (Finset.mem_union_left _ hx))
        v (sub hv) touch cheap
    exact crowded sym L size cost (fun x hx=>bound _ (Finset.mem_union_right _ hx))
      v (sub hv) touch cheap
  have h := single M sub all
  change 25≤S.card at many
  change M.edgeCountIn W.toList≤119 at cost
  omega
#print axioms bright
end Erdos556External.OddLower
