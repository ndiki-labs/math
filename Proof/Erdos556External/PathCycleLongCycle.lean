module
import all Erdos556External.PathCyclePrimitives
import all Erdos556External.EvenCycleParity

/-! Private #556, Christian Hissibini. Path/cycle bound, actual even-cycle
branch. Every path and every odd cycle below is constructed in the given
graphs. This is development, not an admission of FLPS or of #556. -/
namespace Erdos556External.PathCycleLongCycle
open RamseyC9 ExteriorBlockReduction Erdos556 PathCyclePrimitives
set_option autoImplicit false

private theorem filter_cover_length {α : Type} (L : List α) (p q : α → Bool)
    (cover : ∀ x,x∈L → p x=true ∨ q x=true) :
    L.length≤(L.filter p).length+(L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have first := cover x (by simp)
    have rest : ∀ y,y∈xs → p y=true ∨ q y=true := fun y hy => cover y (by simp[hy])
    have tail := ih rest
    cases hp : p x <;> cases hq : q x <;> simp_all
    all_goals omega

private def parityIndex {r : Nat} (s : Fin 2) (i : Fin r) : Fin (2*r) :=
  ⟨2*i.val+s.val,by have := i.isLt;have := s.isLt;omega⟩

private theorem parity_injective {r : Nat} (s : Fin 2) : Function.Injective (parityIndex (r:=r) s) := by
  intro i j same
  have values := congrArg (fun k : Fin (2*r) => k.val) same
  change 2*i.val+s.val=2*j.val+s.val at values
  exact Fin.ext (by omega)

private theorem parity_apart {r : Nat} (i j : Fin r) :
    parityIndex (0 : Fin 2) i≠parityIndex (1 : Fin 2) j := by
  intro same
  have values := congrArg (fun k : Fin (2*r) => k.val) same
  change 2*i.val+0=2*j.val+1 at values
  omega

/-- An actual cycle of order 2m+2 in the other graph forces the wanted
path on u vertices when m+2<=u<=2m+1 and N>=2u-1. The exterior vertices
are counted on the full actual ambient graph, not a witness restriction. -/
theorem even_adverse_cycle_forces_path {N m u : Nat} (two : 2≤m)
    (lower : m+2≤u) (upper : u≤2*m+1) (many : 2*u-1≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) (actual : ContainsExact H (2*m+2)) :
    HasPath G u := by
  classical
  apply Classical.byContradiction
  intro absent
  have noWantedOdd : ¬ContainsExact G (2*m+1) := by
    intro cycle
    exact absent (path_from_cycle (by omega) upper G cycle)
  have actual' : ContainsExact H (2*(m+1)) := by simpa [Nat.mul_add] using actual
  obtain ⟨cycle,injective,rim⟩ := actual'
  let side := fun s : Fin 2 => fun i : Fin (m+1) => cycle (parityIndex s i)
  have distinct : ∀ s,Function.Injective (side s) := fun s => injective.comp (parity_injective s)
  have apart : ∀ i j,side 0 i≠side 1 j := fun i j same => parity_apart i j (injective same)
  have clique : ∀ s i j,i≠j → G.Adj (side s i) (side s j) := by
    intro s i j different
    have diff : parityIndex s i≠parityIndex s j := fun eq => different (parity_injective s eq)
    have parity : (parityIndex s i).val%2=(parityIndex s j).val%2 := by
      have bound := s.isLt
      change (2*i.val+s.val)%2=(2*j.val+s.val)%2
      omega
    apply (EvenCycleParity.parity_cliques_of_even_cycle (r:=m+1) (by omega) H G cycle injective rim
      (fun i j hij => (covers _ _ (fun eq => hij (injective eq))).symm)
      (by simpa [Nat.mul_add] using noOdd)
      (by simpa [Nat.mul_add] using noWantedOdd) _ _ diff parity).2
  have cut : ∀ i j,H.Adj (side 0 i) (side 1 j) := by
    intro i j
    rcases covers _ _ (apart i j) with bad | good
    · exact False.elim (absent (two_cliques_join_path (by omega) (by omega) G
        (side 0) (side 1) (distinct 0) (distinct 1) apart (clique 0) (clique 1) i j bad))
    · exact good
  let E := MaximalCycleRecruitment.exterior cycle
  obtain ⟨eDistinct,total,eOutside⟩ := PathCycleWindow.canonical_exterior_data cycle injective
  change E.Nodup at eDistinct
  change 2*(m+1)+E.length=N at total
  let contact := fun (s : Fin 2) (x : Fin N) => decide (∀ i,G.Adj (side s i) x)
  have covered : ∀ x,x∈E → contact 0 x=true ∨ contact 1 x=true := by
    intro x hx
    by_cases first : ∀ i,G.Adj (side 0 i) x
    · exact Or.inl (by simpa [contact] using first)
    by_cases last : ∀ i,G.Adj (side 1 i) x
    · exact Or.inr (by simpa [contact] using last)
    obtain ⟨i,hi⟩ := Classical.not_forall.mp first
    obtain ⟨j,hj⟩ := Classical.not_forall.mp last
    have away : ∀ s k,side s k≠x := fun s k => (eOutside x hx (parityIndex s k)).symm
    have left : H.Adj x (side 0 i) := by
      exact H.symmetric ((covers _ _ (away 0 i)).resolve_left hi)
    have right : H.Adj (side 1 j) x := (covers _ _ (away 1 j)).resolve_left hj
    exact False.elim (noOdd (opposite_attachment_cycle two H (side 0) (side 1)
      (distinct 0) (distinct 1) apart cut (by omega) (by omega) x (away 0) (away 1) i j left right))
  have counted := filter_cover_length E (contact 0) (contact 1) covered
  have oneLarge : ∃ s : Fin 2,u-(m+1)≤(E.filter (contact s)).length := by
    by_cases large : u-(m+1)≤(E.filter (contact 0)).length
    · exact ⟨0,large⟩
    · exact ⟨1,by omega⟩
  obtain ⟨s,large⟩ := oneLarge
  let L := E.filter (contact s)
  have lDistinct : L.Nodup := eDistinct.filter _
  have largeL : u-(m+1)≤L.length := large
  let W := fun i : Fin (u-(m+1)) => BoolDomainTransport.label L ⟨i.val,by have := i.isLt;omega⟩
  have wi : Function.Injective W := by
    intro i j equal
    have index := BoolDomainTransport.label_injective L lDistinct equal
    exact Fin.ext (congrArg (fun k : Fin L.length => k.val) index)
  have member : ∀ i,W i∈L := fun _ => List.getElem_mem _
  have away : ∀ i j,side s i≠W j := by
    intro i j
    have inside : W j∈E := (List.mem_filter.mp (member j)).1
    exact (eOutside _ inside (parityIndex s i)).symm
  have fullcut : ∀ i j,G.Adj (side s i) (W j) := by
    intro i j
    have inside := (List.mem_filter.mp (member j)).2
    have all : ∀ k,G.Adj (side s k) (W j) := by simpa [contact] using inside
    exact all i
  have path := split_clique_has_path (show u-(m+1)≤m+1 by omega) G
    (side s) W (distinct s) wi away (clique s) fullcut
  have length : (m+1)+(u-(m+1))=u := by omega
  exact absent (by simpa only [length] using path)

#print axioms Erdos556External.PathCycleLongCycle.even_adverse_cycle_forces_path
end Erdos556External.PathCycleLongCycle
