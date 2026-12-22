module
import all Erdos556External.ExactLongDetours
import all Erdos556External.EvenAdaptiveDepartures
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all RamseyC9.LongCycle13

namespace Erdos556External.EvenCyclicDepartureCapacity
open RamseyC9 Finset
open scoped Classical BigOperators

private def spread {n : Nat} (S : Finset (Fin n)) : Nat → Finset (Fin n)
  | 0 => S
  | k+1 => spread S k ∪ (spread S k).image (fun i => cycleStep i 1)

private theorem mem_spread {n : Nat} (S : Finset (Fin n)) (k : Nat) (x : Fin n)
    (mem : x ∈ spread S k) : ∃ y∈S,∃ d≤k,cycleStep y d=x := by
  induction k generalizing x with
  | zero =>
    refine ⟨x,mem,0,by decide,Fin.ext ?_⟩
    simpa only [cycleStep,Nat.add_zero] using Nat.mod_eq_of_lt x.isLt
  | succ k ih =>
    rcases Finset.mem_union.mp mem with old | next
    · obtain ⟨y,yS,d,dk,equal⟩ := ih x old
      exact ⟨y,yS,d,by omega,equal⟩
    obtain ⟨z,zS,rfl⟩ := Finset.mem_image.mp next
    obtain ⟨y,yS,d,dk,rfl⟩ := ih z zS
    exact ⟨y,yS,d+1,by omega,(cycleStep_add y d 1).symm⟩

private theorem enlarge {n : Nat} (S : Finset (Fin n))
    (inhabit : S.Nonempty) (proper : S≠Finset.univ) :
    S.card < (S∪S.image (fun i=>cycleStep i 1)).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
  intro invariant
  have closed (x : Fin n) (hx : x∈S) : cycleStep x 1∈S := by
    have member : cycleStep x 1∈S∪S.image (fun i=>cycleStep i 1) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    exact invariant.symm ▸ member
  obtain ⟨a,ha⟩ := inhabit
  have along (k : Nat) : cycleStep a k∈S := by
    induction k with
    | zero =>
      have eq : cycleStep a 0 = a := Fin.ext (by simpa [cycleStep] using Nat.mod_eq_of_lt a.isLt)
      exact eq.symm ▸ ha
    | succ k ih => simpa only [cycleStep_add] using closed _ ih
  apply proper
  apply Finset.eq_univ_of_forall
  intro x
  have onto : Function.Surjective (fun t : Fin n=>cycleStep a t.val) :=
    Finite.surjective_of_injective (cycleRotation_injective a)
  obtain ⟨d,rfl⟩ := onto x
  exact along d.val

private theorem subset_spread {n : Nat} (S : Finset (Fin n)) (k : Nat) : S⊆spread S k := by
  induction k with
  | zero => exact fun _ h=>h
  | succ k ih => exact ih.trans Finset.subset_union_left

private theorem spread_card {n : Nat} (S : Finset (Fin n)) (inhabit : S.Nonempty) (k : Nat)
    (proper : ∀ j≤k,spread S j≠Finset.univ) : S.card+k≤(spread S k).card := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    have last := enlarge (spread S k) (inhabit.mono (subset_spread S k)) (proper k (by omega))
    have previous := ih (fun j hj=>proper j (by omega))
    change S.card+(k+1)≤(spread S k∪(spread S k).image (fun i=>cycleStep i 1)).card
    omega

theorem block_bound {w : Nat} (wide : 8≤w) (S : Finset (Fin (8+w)))
    (absent : ∀ i∈S,∀ j∈S,¬((i.val+8≤ j.val) ∧ (j.val≤ i.val+w))) : S.card≤8 := by
  classical
  by_cases empty : S=∅
  · simp [empty]
  have inhabit : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let T := S.image (fun i=>cycleStep i 8)
  have rotation : Function.Injective (fun i : Fin (8+w)=>cycleStep i 8) := by
    intro a b same
    have eq := congrArg (fun i => cycleStep i w) same
    simpa only [cycleStep_add,cycleStep_period] using eq
  have count : T.card=S.card := Finset.card_image_of_injective S rotation
  have present : T.Nonempty := inhabit.image _
  have disjoint (k : Nat) (bound : k≤w-8) : Disjoint S (spread T k) := by
    apply Finset.disjoint_left.mpr
    intro x xS xT
    obtain ⟨y,hy,d,dk,same⟩ := mem_spread T k x xT
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    rw [cycleStep_add] at same
    have aLt := a.isLt
    have xLt := x.isLt
    have values : (a.val+(8+d))%(8+w)=x.val := congrArg Fin.val same
    by_cases straight : a.val+(8+d)<8+w
    · rw [Nat.mod_eq_of_lt straight] at values
      exact absent a ha x xS ⟨by omega,by omega⟩
    have wrap : a.val+(8+d)=(8+w)+(a.val+(8+d)-(8+w)) := by omega
    rw [wrap,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : a.val+(8+d)-(8+w)<8+w)] at values
    exact absent x xS a ha ⟨by omega,by omega⟩
  have room (k : Nat) (bound : k≤w-8) : spread T k≠Finset.univ := by
    intro full
    obtain ⟨x,hx⟩ := inhabit
    exact Finset.disjoint_left.mp (disjoint k bound) hx (full.symm ▸ Finset.mem_univ x)
  have big := spread_card T present (w-8) room
  have sum := Finset.card_le_univ (S ∪ spread T (w-8))
  rw [Finset.card_union_of_disjoint (disjoint (w-8) (by omega)),Fintype.card_fin] at sum
  omega

def blockCapacity (p w : Nat) : Nat :=
  8*(p/(8+w))+min 8 (p%(8+w)+1)

def Enough (p w d : Nat) : Prop :=
  EvenDepartureSpan.Enough p w d ∨ blockCapacity p w<d

instance (p w d : Nat) : Decidable (Enough p w d) := by
  unfold Enough
  infer_instance

theorem select {p u d : Nat} (positive : 1≤d) (wide : 8≤u)
    (enough : Enough p u d) (f : Fin d → Fin (p+1)) (injective : Function.Injective f) :
    ∃ i j, (f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+u := by
  classical
  rcases enough with old | count
  · exact EvenAdaptiveDepartures.select positive wide old f injective
  by_contra absent
  let index (i : Fin d) := (f i).val/(8+u)
  let group (k : Nat) : Finset (Fin d) := univ.filter (fun i=>index i=k)
  let residue (i : Fin d) : Fin (8+u) := ⟨(f i).val%(8+u),Nat.mod_lt _ (by omega)⟩
  have code {k : Nat} (i j : Fin d) (hi : i∈group k) (hj : j∈group k)
      (same : residue i = residue j) : i=j := by
    have iBlock := (mem_filter.mp hi).2
    have jBlock := (mem_filter.mp hj).2
    change (f i).val/(8+u)=k at iBlock
    change (f j).val/(8+u)=k at jBlock
    have remainders := congrArg Fin.val same
    change (f i).val%(8+u)=(f j).val%(8+u) at remainders
    have left := Nat.mod_add_div (f i).val (8+u)
    have right := Nat.mod_add_div (f j).val (8+u)
    rw [iBlock] at left
    rw [jBlock] at right
    exact injective (Fin.ext (by omega))
  have cap (k : Nat) : (group k).card≤8 := by
    have limited := block_bound wide ((group k).image residue) (by
      intro x hx y hy clash
      obtain ⟨i,hi,ex⟩ := mem_image.mp hx
      obtain ⟨j,hj,ey⟩ := mem_image.mp hy
      have iBlock := (mem_filter.mp hi).2
      have jBlock := (mem_filter.mp hj).2
      change (f i).val/(8+u)=k at iBlock
      change (f j).val/(8+u)=k at jBlock
      have tx := congrArg Fin.val ex
      have ty := congrArg Fin.val ey
      change (f i).val%(8+u)=x.val at tx
      change (f j).val%(8+u)=y.val at ty
      have left := Nat.mod_add_div (f i).val (8+u)
      have right := Nat.mod_add_div (f j).val (8+u)
      rw [iBlock] at left
      rw [jBlock] at right
      exact absent ⟨i,j,by have := clash.1; omega,by have := clash.2; omega⟩)
    rw [card_image_of_injOn (fun i hi j hj same=>code i j hi hj same)] at limited
    exact limited
  have lastCap : (group (p/(8+u))).card≤p%(8+u)+1 := by
    let encode (i : group (p/(8+u))) : Fin (p%(8+u)+1) :=
      ⟨(residue i.val).val,by
        have iBlock := (mem_filter.mp i.property).2
        have fits := (f i.val).isLt
        change (f i.val).val/(8+u)=p/(8+u) at iBlock
        change (f i.val).val%(8+u)<p%(8+u)+1
        have left := Nat.mod_add_div (f i.val).val (8+u)
        have right := Nat.mod_add_div p (8+u)
        rw [iBlock] at left
        omega⟩
    have inj : Function.Injective encode := by
      intro i j same
      have vals := congrArg (fun x : Fin (p%(8+u)+1) => x.val) same
      exact Subtype.ext (code i.val j.val i.property j.property (Fin.ext vals))
    have bound := Fintype.card_le_of_injective encode inj
    simpa only [Fintype.card_coe,Fintype.card_fin] using bound
  have into : Set.MapsTo index (↑(univ : Finset (Fin d))) (↑(Finset.range (p/(8+u)+1))) := by
    intro i _
    have fits := (f i).isLt
    apply Finset.mem_range.mpr
    change (f i).val/(8+u)<p/(8+u)+1
    have quot : (f i).val/(8+u)≤p/(8+u) := Nat.div_le_div_right (show (f i).val ≤ p by omega)
    omega
  have sum := card_eq_sum_card_fiberwise into
  change (univ : Finset (Fin d)).card=∑ k∈Finset.range (p/(8+u)+1),(group k).card at sum
  rw [card_univ,Fintype.card_fin,Finset.sum_range_succ] at sum
  have other : (∑ k∈Finset.range (p/(8+u)),(group k).card)≤8*(p/(8+u)) := by
    have estimate := Finset.sum_le_sum (s := Finset.range (p/(8+u))) (fun k _=>cap k)
    simpa only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_range,Nat.mul_comm] using estimate
  unfold blockCapacity at count
  have endCap : (group (p/(8+u))).card≤min 8 (p%(8+u)+1) := Nat.le_min.mpr ⟨cap _,lastCap⟩
  omega

#print axioms block_bound
#print axioms select

end Erdos556External.EvenCyclicDepartureCapacity
