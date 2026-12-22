module
public meta import Lean.PrivateName
import all C13Order47AuxiliaryRoutes
import all C13TerminalPentagonSplice
import all C13RimCutContacts

/-! Christian Hissibini, private. Contact sums on a prescribed set of
endpoints in the physical terminal cut of two pentagons. -/
namespace Erdos556External.C13Order47AttachmentSums

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

macro "anchorReturn47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalPentagonAnchors name.getId))

def charge {n m : Nat} {G : Graph n} (P : Rim G 5) (L : Fin m ↪ Fin n)
    (x : Fin m) : Nat := (touches P (L x)).card

theorem cap {n m : Nat} (G : Graph n) (P : Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (clean : Disjoint (Set.range P.vertices) (Set.range L))
    (x : Fin m) : charge P L x≤2 :=
  at_most_two_contacts G P (by decide) (by decide) short _
    (fun j same=>Set.disjoint_left.mp clean ⟨j,same⟩ ⟨x,rfl⟩)

private theorem active {n m : Nat} {G : Graph n} (P : Rim G 5) (L : Fin m ↪ Fin n) {x : Fin m}
    (pos : 0<charge P L x) : ∃ a,(relation G).Adj (P.vertices a) (L x) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  exact ⟨a,(touches_iff P _ _).mp ha⟩

private theorem sum_limit {m : Nat} (W : Finset (Fin m)) (f : Fin m→Nat) (k : Nat)
    (cap : ∀ x∈W,f x≤k) : (∑ x∈W,f x)≤k*W.card := by
  have h := Finset.sum_le_sum cap
  simpa [Nat.mul_comm] using h

private theorem one_vertex {m : Nat} (W : Finset (Fin m)) (f : Fin m→Nat)
    {x : Fin m} (here : x∈W) (zero : ∀ y∈W,y≠x → f y=0) :
    (∑ y∈W,f y)=f x := by
  have rest : (∑ y∈W.erase x,f y)=0 :=
    Finset.sum_eq_zero (fun y hy=>zero y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)
  have h := Finset.sum_erase_add W f here
  omega

theorem lone {n m : Nat} (G : Graph n) (P : Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range P.vertices) (Set.range L)) (W : Finset (Fin m))
    (routes : ∀ {x y},x∈W → y∈W → x≠y →
      C13TerminalPentagonAnchors.ReturnOptions (relation (G.induced L L.injective)) x y) :
    (∑ x∈W,charge P L x)≤max W.card 2 := by
  by_cases all : ∀ x∈W,charge P L x≤1
  · exact (by simpa using sum_limit W (charge P L) 1 all : _≤W.card).trans (Nat.le_max_left _ _)
  push Not at all
  obtain ⟨x,hx,two⟩ := all
  have zero (y : Fin m) (hy : y∈W) (ne : y≠x) : charge P L y=0 := by
    by_contra nz
    obtain ⟨a,anchor⟩ := active P L (Nat.pos_of_ne_zero nz)
    have single : touches P (L x)⊆{a} := by
      intro b hb
      apply Finset.mem_singleton.mpr
      exact C13TerminalPentagonAnchors.coincide G P L clean avoid (routes hx hy ne.symm)
        ((touches_iff P _ _).mp hb) anchor
    have atMost := Finset.card_le_card single
    simp at atMost
    exact Nat.not_le_of_gt two atMost
  rw [one_vertex W _ hx zero]
  exact (cap G P L short clean x).trans (Nat.le_max_right _ _)

theorem eight {n m : Nat} (G : Graph n) (P : Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range P.vertices) (Set.range L)) (W : Finset (Fin m))
    (routes : ∀ {x y},x∈W → y∈W → x≠y →
      Nonempty ((relation (G.induced L L.injective)).SimplePath 8 x y)) :
    (∑ x∈W,charge P L x)≤W.card+1 := by
  by_cases all : ∀ x∈W,charge P L x≤1
  · have h := sum_limit W (charge P L) 1 all
    omega
  push Not at all
  obtain ⟨x,hx,two⟩ := all
  have xcap := cap G P L short clean x
  have exactTwo : charge P L x=2 := by omega
  have rest (y : Fin m) (hy : y∈W.erase x) : charge P L y≤1 := by
    obtain ⟨ne,hy'⟩ := Finset.mem_erase.mp hy
    have ycap := cap G P L short clean y
    by_contra! high
    obtain ⟨path⟩ := routes hx hy' ne.symm
    have twoY : charge P L y=2 := by omega
    exact avoid (C13PentagonEightContacts.closes G P L short clean exactTwo twoY path)
  have h := sum_limit (W.erase x) (charge P L) 1 rest
  rw [Nat.one_mul] at h
  have count := Finset.card_erase_of_mem hx
  rw [count] at h
  rw [←Finset.sum_erase_add W (charge P L) hx]
  have pos : 0<W.card := Finset.card_pos.mpr ⟨x,hx⟩
  exact (Nat.add_le_add h xcap).trans (by omega)

theorem no_coexistence {m : Nat} (U V : Finset (Fin m)) (f g : Fin m→Nat)
    (forbidden : ∀ x∈U,∀ y∈V,0<f x → 0<g y → False) :
    (∑ x∈U,f x)=0 ∨ (∑ y∈V,g y)=0 := by
  by_cases left : ∀ x∈U,f x=0
  · exact Or.inl (Finset.sum_eq_zero left)
  push Not at left
  obtain ⟨x,hx,pos⟩ := left
  exact Or.inr (Finset.sum_eq_zero (fun y hy=>Nat.eq_zero_of_not_pos
    (fun right=>forbidden x hx y hy (Nat.pos_of_ne_zero pos) right)))

theorem joined {m : Nat} (W : Finset (Fin m)) (f g : Fin m→Nat)
    (fCap : ∀ x∈W,f x≤2) (gCap : ∀ x∈W,g x≤2)
    (fLone : (∑ x∈W,f x)≤max W.card 2) (gLone : (∑ x∈W,g x)≤max W.card 2)
    (exclude : ∀ x∈W,∀ y∈W,x≠y → 0<f x → 0<g y → False) :
    (∑ x∈W,f x)+(∑ x∈W,g x)≤max W.card 4 := by
  by_cases fZero : ∀ x∈W,f x=0
  · rw [Finset.sum_eq_zero fZero,Nat.zero_add]
    exact gLone.trans (max_le_max (Nat.le_refl _) (by decide))
  by_cases gZero : ∀ x∈W,g x=0
  · rw [Finset.sum_eq_zero gZero,Nat.add_zero]
    exact fLone.trans (max_le_max (Nat.le_refl _) (by decide))
  push Not at fZero gZero
  obtain ⟨x,hx,fx⟩ := fZero
  obtain ⟨y,hy,gy⟩ := gZero
  have same : x=y := by
    by_contra ne
    exact exclude x hx y hy ne (Nat.pos_of_ne_zero fx) (Nat.pos_of_ne_zero gy)
  subst y
  rw [one_vertex W f hx (fun z hz nz=>Nat.eq_zero_of_not_pos
    (fun pos=>exclude z hz x hx nz pos (Nat.pos_of_ne_zero gy))),
    one_vertex W g hx (fun z hz nz=>Nat.eq_zero_of_not_pos
      (fun pos=>exclude x hx z hz nz.symm (Nat.pos_of_ne_zero fx) pos))]
  have a := fCap x hx
  have b := gCap x hx
  exact (by omega : f x+g x≤4).trans (Nat.le_max_right _ _)

theorem one_bridge {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (avoid : ¬G.ContainsCycle 13) (bridge : 0<count P Q) {x y : Fin m}
    (routes : ∀ l,2≤l → l≤10 → l%2=0 →
      Nonempty ((relation (G.induced L L.injective)).SimplePath l x y))
    (px : 0<charge P L x) (qy : 0<charge Q L y) : False := by
  obtain ⟨a,atA⟩ := active P L px
  obtain ⟨b,atB⟩ := active Q L qy
  have someRow : ∃ i : Fin 5,0<(touches Q (P.vertices i)).card := by
    by_contra! h
    have zero : count P Q=0 := Finset.sum_eq_zero (fun i _=>Nat.eq_zero_of_le_zero (h i))
    omega
  obtain ⟨u,hu⟩ := someRow
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hu
  exact avoid (C13TerminalPentagonSplice.closes_with_one_cut G P Q L apart pc qc atA atB
    ((relation G).symmetric ((touches_iff Q _ _).mp hv)) (Or.inl routes))


theorem opposite_rim {n m : Nat} (G : Graph n) (P : Rim G 5) (L : Fin m ↪ Fin n)
    (clean : Disjoint (Set.range P.vertices) (Set.range L)) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin m}
    (routes : ∀ l,7≤l → l≤11 → l%2=1 →
      Nonempty ((relation (G.induced L L.injective)).SimplePath l x y))
    (px : 0<charge P L x) (py : 0<charge P L y) : False := by
  obtain ⟨a,ha⟩ := active P L px
  obtain ⟨b,hb⟩ := active P L py
  obtain ⟨d,parity,turn⟩ := (anchorReturn47% Erdos556External.C13TerminalPentagonAnchors.even_arc) b a
  have fit := d.isLt
  obtain ⟨path⟩ := routes (11-d.val) (by omega) (by omega) (by omega)
  exact avoid ((anchorReturn47% Erdos556External.C13TerminalPentagonAnchors.with_return)
    G P L clean path ha hb turn fit (by omega))

theorem two_bridges {n m : Nat} (G : Graph n) (P Q : Rim G 5) (L : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range L)) (qc : Disjoint (Set.range Q.vertices) (Set.range L))
    (avoid : ¬G.ContainsCycle 13) (bridge : 2≤count P Q) {x y : Fin m}
    (routes : ∀ l,5≤l → l≤9 → l%2=1 →
      Nonempty ((relation (G.induced L L.injective)).SimplePath l x y))
    (px : 0<charge P L x) (qy : 0<charge Q L y) : False := by
  classical
  obtain ⟨a,atA⟩ := active P L px
  obtain ⟨b,atB⟩ := active Q L qy
  have only {u v : Fin 5} (edge : (relation G).Adj (P.vertices u) (Q.vertices v)) :
      u=a ∧ v=b := by
    by_contra bad
    have distinct : a≠u ∨ b≠v := by
      by_contra! same
      exact bad ⟨same.1.symm,same.2.symm⟩
    exact avoid (C13TerminalPentagonSplice.closes_with_one_cut G P Q L apart pc qc atA atB
      edge (Or.inr ⟨distinct,routes⟩))
  have width (u : Fin 5) : (touches Q (P.vertices u)).card≤ if u=a then 1 else 0 := by
    by_cases same : u=a
    · have subset : touches Q (P.vertices u)⊆{b} := by
        intro v hv
        exact Finset.mem_singleton.mpr (only ((relation G).symmetric ((touches_iff Q _ _).mp hv))).2
      simpa [same] using Finset.card_le_card subset
    have empty : touches Q (P.vertices u)=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv=>
      same (only ((relation G).symmetric ((touches_iff Q _ _).mp hv))).1)
    simp [same,empty]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>width i)
  change count P Q≤_ at total
  have singleton : (Finset.univ : Finset (Fin 5)).filter (fun u=>u=a)={a} := by ext i;simp
  rw [←Finset.sum_filter,singleton,Finset.sum_singleton] at total
  omega

theorem complement {m : Nat} (W U : Finset (Fin m)) (inside : U⊆W) (f : Fin m→Nat)
    (cap : ∀ x∈W,f x≤4) :
    (∑ x∈W,f x)≤(∑ x∈U,f x)+4*(W.card-U.card) := by
  classical
  have rest := sum_limit (W\U) f 4 (fun x hx=>cap x (Finset.mem_sdiff.mp hx).1)
  rw [Finset.card_sdiff_of_subset inside] at rest
  have equal := Finset.sum_sdiff (s₁:=U) (s₂:=W) inside (f:=f)
  omega


#print axioms lone
#print axioms eight
#print axioms joined
#print axioms one_bridge
end Erdos556External.C13Order47AttachmentSums

