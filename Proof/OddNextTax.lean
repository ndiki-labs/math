module
import all OddNextRows
namespace Erdos556External.OddNext
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open OddBelow (vacant sparse_sum hand)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {m : Nat} {c : Col m} {b : Fin 3} {A B W Z X Y U R : Finset (V m)}

theorem numbers {w x y r d : Nat} (n : w=34 ∨ w=35) (count : x+y+r=w)
    (l : 12≤x) (more : w=35→13≤x)
    (lo : 1≤y) (hi : y≤6)
    (cost : (w=34→d≤94+x+y) ∧ (w=35→d≤81+x+y))
    (tax : 12*(x-1)+(x-12)*12+y*r+r*y≤2*d) :
    w=34 ∧ y≤2 ∧ x+y≤15 ∧ (2≤y→x=12) := by
  rw [Nat.mul_comm r y] at tax
  have result : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 := by omega
  rcases result with e|e|e|e|e|e <;> rw [e] at tax <;> omega

theorem tax (M : Graph (8*m+1)) (inX : X⊆W) (inY : Y⊆W) (inR : R⊆W)
    (sub : U⊆X) (card : U.card=12)
    (sep : Disjoint X Y) (out : Disjoint (X∪Y) R)
    (blocked : ∀ x∈U,∀ y∈X,x≠y→M.Adj x y)
    (banned : ∀ y∈Y,∀ r∈R,M.Adj y r) :
    12*(X.card-1)+(X.card-12)*12+Y.card*R.card+R.card*Y.card≤2*M.edgeCountIn W.toList := by
  let f := M.degreeIn W.toList
  have left (x : V m) (hx : x∈U) : X.card-1≤f x := by
    rw [←Finset.card_erase_of_mem (sub hx)]
    exact row M _ ((Finset.erase_subset _ _).trans inX)
      (fun _ h=>blocked _ hx _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1.symm)
  have rest (x : V m) (hx : x∈X \ U) : 12≤f x := by
    rw [←card]
    exact row M _ (sub.trans inX) (fun y hy=>M.symmetric (blocked _ hy _ (Finset.mem_sdiff.mp hx).1
      (fun e=>(Finset.mem_sdiff.mp hx).2 (e ▸ hy))))
  have sum := sparse_sum X U f sub _ _ left rest
  rw [card] at sum
  have a : Y.card*R.card≤∑ y∈Y,f y := by
    have lower (y : V m) (h : y∈Y) : R.card≤f y := row M _ inR (banned _ h)
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum lower : (∑ _∈Y,R.card)≤∑ y∈Y,f y)
  have d : R.card*Y.card≤∑ r∈R,f r := by
    have lower (r : V m) (h : r∈R) : Y.card≤f r :=
      row M _ inY (fun y hy=>M.symmetric (banned _ hy _ h))
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum lower : (∑ _∈R,Y.card)≤∑ r∈R,f r)
  have all := Nat.add_le_add (Nat.add_le_add sum a) d
  rw [←Finset.sum_union sep,←Finset.sum_union out] at all
  rw [←hand M]
  exact all.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (Finset.union_subset inX inY) inR) (fun _ _ _=>Nat.zero_le _))

theorem low_six (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z)
    (size : 34≤W.card) (cap : (missing (colourGraph c sym b)).edgeCountIn W.toList≤128)
    (sub : U⊆W) (card : U.card=12) (inY : Y⊆W) (ind : indep c b U)
    (a : ∀ u∈U,hits c b A u) (d : ∀ y∈Y,hits c b B y) : Y.card≤6 := by
  by_contra! high
  let M := missing (colourGraph c sym b)
  obtain ⟨T,subT,nT⟩ := Finset.exists_subset_card_eq (show 7≤Y.card by omega)
  obtain ⟨u,hu,least⟩ := Finset.exists_min_image U (M.degreeIn W.toList)
    (Finset.card_pos.mp (show 0<U.card by omega))
  have bound : 11≤M.degreeIn W.toList u := by
    rw [show 11=(U.erase u).card by rw [Finset.card_erase_of_mem hu,card]]
    exact row M _ ((Finset.erase_subset _ _).trans sub) (fun v hv=>
      ⟨(Finset.mem_erase.mp hv).1.symm,fun e=>ind _ hu _ (Finset.mem_erase.mp hv).2 e.1 e.2⟩)
  have sep : Disjoint U T := Finset.disjoint_left.mpr (fun _ h k=>
    L.only _ (inY (subT k)) (d _ (subT k)) (a _ h))
  have right (y : V m) (hy : y∈T) : 32-M.degreeIn W.toList u≤M.degreeIn W.toList y := by
    have f := pair sym L _ _ (inY (subT hy)) (sub hu) (d _ (subT hy)) (a _ hu)
    change W.card≤M.degreeIn W.toList y+M.degreeIn W.toList u+2 at f
    omega
  have edge := rows M sub (subT.trans inY) sep least right
  rw [card,nT] at edge
  change M.edgeCountIn W.toList≤128 at cap
  omega

theorem empty_row (eq : m=16) (L : Layout c b A B W Z) (wide : 3*m≤A.card)
    (large : 2*m+5≤B.card) (stock : 33≤Z.card)
    (small : (W.filter (hits c b B)).card≤6)
    (w : V m) (hw : w∈W) (no : ¬hits c b A w) :
    (∀ y∈W,hits c b B y→y≠w→c y w≠b) ∧
      ∃ T : Finset (V m), T⊆W.filter (hits c b A) ∧ 12≤T.card ∧ ∀ x∈T,x≠w ∧ c x w=b := by
  let T := Z.filter fun x=>x≠w ∧ c x w=b ∧ (hits c b A x ∨ hits c b B x)
  have n : Z.card≤T.card+(m+5) := vacant L wide large _ hw no
  have many : 12≤T.card := by omega
  have get (x : V m) (hx : x∈T) :
      x∈Z ∧ x≠w ∧ c x w=b ∧ (hits c b A x ∨ hits c b B x) := Finset.mem_filter.mp hx
  have any : ∃ x∈T,hits c b A x := by
    by_contra none
    have sub : T⊆W.filter (hits c b B) := by
      intro x hx
      obtain ⟨h,_,_,p⟩ := get _ hx
      exact Finset.mem_filter.mpr ⟨L.sub h,p.resolve_left (fun e=>none ⟨_,hx,e⟩)⟩
    have d := Finset.card_le_card sub
    omega
  obtain ⟨u,hu,hit⟩ := any
  have miss (y : V m) (hy : y∈W) (k : hits c b B y) (ne : y≠w) (e : c y w=b) : False := by
    obtain ⟨h,g,f,_⟩ := get _ hu
    have yu : y≠u := fun t=>L.only y hy k (t.symm ▸ hit)
    exact L.avoid _ hy k _ hw _ (L.sub h) ne yu g.symm e hit ((L.sym _ _).trans f)
  refine ⟨miss,T,?_,many,fun x hx=>⟨(get x hx).2.1,(get x hx).2.2.1⟩⟩
  intro x hx
  obtain ⟨h,g,f,p⟩ := get _ hx
  exact Finset.mem_filter.mpr ⟨L.sub h,p.resolve_right (fun k=>miss _ (L.sub h) k g f)⟩

#print axioms empty_row
#print axioms tax
#print axioms numbers
end Erdos556External.OddNext
