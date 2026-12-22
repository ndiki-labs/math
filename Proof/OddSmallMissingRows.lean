module
import all OddSmallSelection
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.CutEdgeBudget
namespace Erdos556External.OddSmallSelection
open Erdos556 RamseyC9 EdgeDeficitBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {m : Nat} {c : (Col m)} {b : Fin 3} {A B W Z : Finset (V m)}

private theorem blank (sym : ∀ x y,c x y=c y x) (U : Finset (V m)) (free : indep c b U) :
    ((missing (colourGraph c sym b)).edgeCountIn U.toList) = Nat.choose U.card 2 := by
  have zero := CutEdgeBudget.independent_edges_zero (colourGraph c sym b) U.toList
    (fun x hx y hy e=>free x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) e.1 e.2)
  have eq := edges_partition (colourGraph c sym b) U.toList U.nodup_toList
  rwa [zero,Nat.zero_add,Finset.length_toList] at eq

theorem absent (sym : ∀ x y,c x y=c y x) (xs : List (V m)) (U T : Finset (V m))
    (inU : U⊆xs.toFinset) (inT : T⊆xs.toFinset) (sep : Disjoint U T)
    (left : indep c b U) (right : indep c b T) :
    Nat.choose U.card 2+Nat.choose T.card 2≤(missing (colourGraph c sym b)).edgeCountIn xs := by
  let G := missing (colourGraph c sym b)
  have nd : (U.toList++T.toList).Nodup := by
    refine List.nodup_append.mpr ⟨U.nodup_toList,T.nodup_toList,?_⟩
    intro x hu y ht eq;subst y
    exact Finset.disjoint_left.mp sep (Finset.mem_toList.mp hu) (Finset.mem_toList.mp ht)
  have sub : U.toList++T.toList⊆xs := by
    intro x hx
    apply List.mem_toFinset.mp
    rcases List.mem_append.mp hx with h|h
    · exact inU (Finset.mem_toList.mp h)
    exact inT (Finset.mem_toList.mp h)
  obtain ⟨ys,perm,part⟩ := List.subperm_of_subset nd sub
  have le := sublist_edges G part
  rw [G.edgeCountIn_perm perm,G.edgeCountIn_append] at le
  have a : G.edgeCountIn U.toList=Nat.choose U.card 2 := blank sym U left
  have d : G.edgeCountIn T.toList=Nat.choose T.card 2 := blank sym T right
  change Nat.choose U.card 2+Nat.choose T.card 2≤G.edgeCountIn xs
  omega

private theorem count_pair (G : Graph (8*m+1)) (xs : List (V m)) (v u : V m)
    (miss : ∀ w∈xs,G.Adj v w ∨ G.Adj u w) :
    xs.length≤G.degreeIn xs v+G.degreeIn xs u := by
  classical
  induction xs with
  | nil => simp [Graph.degreeIn]
  | cons w xs ih =>
    have small := ih (fun x hx=>miss _ (List.mem_cons_of_mem w hx))
    have e := miss w (by simp)
    simp only [Graph.degreeIn,List.countP_cons,List.length_cons] at small ⊢
    rcases e with e|e
    · simp [e];omega
    simp [e];omega

def remainder (W : Finset (V m)) (v u : V m) := (W.erase v).erase u

private theorem two_rows (sym : ∀ x y,c x y=c y x) (L : Layout c b A B W Z) (v u : V m)
    (hv : v∈W) (hu : u∈W) (ev : hits c b B v) (eu : hits c b A u)
    (xs : List (V m)) (inW : W=xs.toFinset) :
    W.card-2+(missing (colourGraph c sym b)).edgeCountIn (remainder W v u).toList≤
      (missing (colourGraph c sym b)).edgeCountIn xs := by
  classical
  have uv : u≠v := fun e=>L.only v hv ev (e ▸ eu)
  let R := remainder W v u
  have get (w : V m) (hw : w∈R.toList) : w≠u ∧ w≠v ∧ w∈W := by
    simpa only [Finset.mem_toList,R,remainder,Finset.mem_erase] using hw
  let G := missing (colourGraph c sym b)
  have avoid (w : V m) (hw : w∈R.toList) : G.Adj v w ∨ G.Adj u w := by
    obtain ⟨a,d,e⟩ := get _ hw
    by_cases edge : c v w=b
    · refine .inr ⟨a.symm,fun present=>?_⟩
      exact L.avoid v hv ev w e u hu d.symm uv.symm a edge eu ((sym w u).trans present.2)
    exact .inl ⟨d.symm,fun present=>edge present.2⟩
  have row := count_pair G R.toList v u avoid
  have de : G.degreeIn R.toList v≤G.degreeIn (u::R.toList) v := by
    simp only [Graph.degreeIn,List.countP_cons];omega
  have nd : (v::u::R.toList).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,R.nodup_toList⟩⟩
    · simp [R,remainder,uv.symm]
    simp [R,remainder]
  have sub : v::u::R.toList⊆xs := by
    intro w hw
    apply List.mem_toFinset.mp
    rw [←inW]
    rcases List.mem_cons.mp hw with e|h
    · rwa [e]
    rcases List.mem_cons.mp h with e|h
    · rwa [e]
    exact (get w h).2.2
  obtain ⟨ys,perm,part⟩ := List.subperm_of_subset nd sub
  have le := sublist_edges G part
  rw [G.edgeCountIn_perm perm] at le
  have n : R.toList.length=W.card-2 := by
    unfold R remainder
    rw [Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨uv,hu⟩),
      Finset.card_erase_of_mem hv]
    omega
  simp only [Graph.edgeCountIn] at le
  change W.card-2+G.edgeCountIn R.toList≤G.edgeCountIn xs
  omega

theorem narrow (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (left : 3*m≤A.card) (right : 3*m≤B.card) (stock : 2*m≤Z.card)
    (xs : List (V m)) (inW : W=xs.toFinset) (sym : ∀ x y,c x y=c y x) :
    W.card-2+(Nat.choose (m-6) 2+Nat.choose (m-6) 2)≤
      (missing (colourGraph c sym b)).edgeCountIn xs := by
  have plenty := L.enough
  obtain ⟨v,hv,hit⟩ : ∃ v∈Z,hits c b B v ∨ hits c b A v := by
    by_contra! none
    exact recruit L left (by omega) (by omega) (fun w h=>(none w h).2) (fun w h=>(none w h).1)
  have pair {P Q : Finset (V m)} (layout : Layout c b P Q W Z) (rev : Layout c b Q P W Z)
      (big : 3*m≤P.card) (wide : 3*m≤Q.card) (found : hits c b Q v) :
      W.card-2+(Nat.choose (m-6) 2+Nat.choose (m-6) 2)≤
        (missing (colourGraph c sym b)).edgeCountIn xs := by
    obtain ⟨U,hU,size,first,seen⟩ := force layout big (by omega) v (layout.sub hv) found
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<U.card by omega)
    obtain ⟨T,hT,more,second,look⟩ := force rev wide (by omega) w (layout.sub (hU hw)) (seen _ hw)
    have disj : Disjoint U T := Finset.disjoint_left.mpr fun x hx hy=>
      layout.only x (layout.sub (hU hx)) (look x hy) (seen x hx)
    have rows := two_rows sym layout v w (layout.sub hv) (layout.sub (hU hw)) found (seen _ hw) xs inW
    apply Nat.le_trans _ rows
    apply Nat.add_le_add_left
    have rs : U.erase w⊆(remainder W v w).toList.toFinset := by
      intro x hx
      obtain ⟨d,u⟩ := Finset.mem_erase.mp hx
      have e : x≠v := fun eq=>layout.only v (layout.sub hv) found (eq ▸ seen x u)
      exact List.mem_toFinset.mpr (Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨d,Finset.mem_erase.mpr ⟨e,layout.sub (hU u)⟩⟩))
    have rt : T.erase v⊆(remainder W v w).toList.toFinset := by
      intro x hx
      obtain ⟨d,t⟩ := Finset.mem_erase.mp hx
      have e : x≠w := fun eq=>Finset.disjoint_left.mp disj hw (eq ▸ t)
      exact List.mem_toFinset.mpr (Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨e,Finset.mem_erase.mpr ⟨d,layout.sub (hT t)⟩⟩))
    have le := absent sym _ _ _ rs rt
      (disj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      (fun x hx y hy=>first x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (fun x hx y hy=>second x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have u := Nat.choose_le_choose 2 (show m-6≤(U.erase w).card by
      rw [Finset.card_erase_of_mem hw];omega)
    have t := Nat.choose_le_choose 2 (show m-6≤(T.erase v).card by
      by_cases inside : v∈T
      · rw [Finset.card_erase_of_mem inside];omega
      rw [Finset.erase_eq_of_notMem inside];omega)
    exact (Nat.add_le_add u t).trans le
  exact hit.elim (pair L R left right) (pair R L right left)

theorem offset (L : Layout c b A B W Z) (left : 3*m≤A.card) (right : 3*m-1≤B.card)
    (stock : 2*m+1≤Z.card) (xs : List (V m)) (inW : W=xs.toFinset) (sym : ∀ x y,c x y=c y x)
    (v : V m) (hv : v∈W) (hit : hits c b B v) :
    W.card-2+Nat.choose (m-5) 2≤(missing (colourGraph c sym b)).edgeCountIn xs := by
  have plenty := L.enough
  obtain ⟨U,hU,size,first,seen⟩ := force L left (by omega) v hv hit
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<U.card by omega)
  have rows := two_rows sym L v w hv (L.sub (hU hw)) hit (seen _ hw) xs inW
  apply Nat.le_trans _ rows
  apply Nat.add_le_add_left
  have rs : U.erase w⊆(remainder W v w).toList.toFinset := by
    intro x hx
    obtain ⟨d,u⟩ := Finset.mem_erase.mp hx
    have e : x≠v := fun eq=>L.only v hv hit (eq ▸ seen x u)
    exact List.mem_toFinset.mpr (Finset.mem_toList.mpr
      (Finset.mem_erase.mpr ⟨d,Finset.mem_erase.mpr ⟨e,L.sub (hU u)⟩⟩))
  have le := absent sym _ _ ∅ rs (Finset.empty_subset _) (by simp)
    (fun x hx y hy=>first x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) (by simp [indep])
  have u := Nat.choose_le_choose 2 (show m-5≤(U.erase w).card by
    rw [Finset.card_erase_of_mem hw];omega)
  exact u.trans ((Nat.le_add_right _ _).trans le)

#print axioms narrow
#print axioms offset
end Erdos556External.OddSmallSelection
