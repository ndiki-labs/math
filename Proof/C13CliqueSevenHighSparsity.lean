module
import all C13CliqueSevenHighAnchors

/-! Christian Hissibini, private. A common high-anchor set rules out
both a high-high edge and a two-edge path between high vertices. -/
namespace Erdos556External.C13CliqueSevenHighSparsity

open RamseyC12 C12CliqueExteriorPaths C13CliqueSevenHighAnchors
set_option autoImplicit false
set_option maxRecDepth 16384

private def word (two : Bool) : Fin 13→Fin 7 ⊕ Fin 6 :=
  if two then
    ![.inl 0,.inr 3,.inr 5,.inr 4,.inl 1,.inr 0,.inl 2,.inr 1,.inl 3,.inr 2,.inl 4,.inl 5,.inl 6]
  else
    ![.inl 0,.inr 5,.inr 0,.inl 1,.inr 1,.inl 2,.inr 2,.inl 3,.inr 3,.inl 4,.inr 4,.inl 5,.inl 6]

private def special (two : Bool) (i j : Fin 6) : Prop :=
  if two then (i=3 ∧ j=5) ∨ (i=5 ∧ j=4) else (i=5 ∧ j=0)

private instance (two : Bool) (i j : Fin 6) : Decidable (special two i j) := by
  unfold special
  split <;> infer_instance

private theorem one_word : ∀ b,Function.Injective (word b) := by decide +kernel

private theorem edges_word : ∀ two (i : Fin 13),
    (∃ a b : Fin 7,a≠b ∧ word two i=.inl a ∧ word two (Erdos556.next i)=.inl b) ∨
    (∃ a : Fin 6,∃ b : Fin 7,b.val < 6 ∧ (two=false ∨ a≠5) ∧
      ((word two i=.inr a ∧ word two (Erdos556.next i)=.inl b) ∨
       (word two i=.inl b ∧ word two (Erdos556.next i)=.inr a))) ∨
    (∃ a b : Fin 6,special two a b ∧ word two i=.inr a ∧ word two (Erdos556.next i)=.inr b) := by
  decide +kernel

private theorem closes {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (two : Bool) (x : Fin 6 ↪ Fin n) (out : ∀ i,x i∉Set.range f)
    (A : Finset (Fin 7)) (size : A.card=6)
    (available : ∀ i : Fin 6,two=false ∨ i≠5 → A⊆attachments G f (x i))
    (links : ∀ i j,special two i j → G.adj (x i) (x j)=true) : G.ContainsCycle 13 := by
  classical
  let e := (finCongr size.symm).trans A.equivFin.symm
  let a : Fin 6 ↪ Fin 7 := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have outside : ∃ r : Fin 7,r∉Set.range a := by
    by_contra! absent
    have cap := Fintype.card_le_of_surjective a absent
    simp at cap
  obtain ⟨r,hr⟩ := outside
  let g := (appendAnchor%) a r hr
  let map : Fin 7⊕Fin 6→Fin n := Sum.elim (f∘g) x
  have support (j : Fin 7) (stock : j.val < 6) : g j∈A := by
    let i : Fin 6 := ⟨j.val,stock⟩
    have eq : i.castSucc=j := Fin.ext rfl
    rw [←eq]
    simp only [g,anchorOld%]
    exact (e i).property
  have once : Function.Injective map := by
    intro u v eq
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (g.injective (f.injective eq))
      | inr j => exact (out j ⟨g a,eq⟩).elim
    | inr i =>
      cases v with
      | inl b => exact (out i ⟨g b,eq.symm⟩).elim
      | inr j => exact congrArg Sum.inr (x.injective eq)
  refine ⟨map∘word two,once.comp (one_word two),?_⟩
  intro i j next
  have eq : Erdos556.next i=j := Fin.ext next.symm
  subst j
  change G.adj (map (word two i)) (map (word two (Erdos556.next i)))=true
  rcases edges_word two i with ⟨a,b,ne,left,right⟩|⟨a,b,small,perm,⟨left,right⟩|⟨left,right⟩⟩|⟨a,b,key,left,right⟩
  · rw [left,right]
    exact clique _ _ (fun h=>ne (g.injective h))
  · rw [left,right]
    exact attached (available a perm (support b small))
  · rw [left,right]
    exact (G.symm _ _).trans (attached (available a perm (support b small)))
  rw [left,right]
  exact links a b key

theorem stable {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (S : Finset (Fin n))
    (out : ∀ z∈S,z∉Set.range f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) (large : 6≤(highSet G f S).card)
    {x y : Fin n} (hx : x∈highSet G f S) (hy : y∈highSet G f S) : G.adj x y≠true := by
  classical
  intro xy
  have ne : x≠y := by rintro rfl;simp [G.loopless] at xy
  obtain ⟨g,first,last,covered⟩ := choose_ends (highSet G f S) hx hy ne large
  have clean (i : Fin 6) := out (g i) (Finset.mem_of_mem_filter _ (covered i))
  have high : (attachments G f x).card=6 := (Finset.mem_filter.mp hx).2
  refine avoid (closes G f clique false g clean (attachments G f x) high ?_ ?_)
  · intro i _
    exact le_of_eq (common G f S out clique avoid large hx (covered i))
  intro a b permit
  have : a=5 ∧ b=0 := permit
  rw [this.1,this.2,last,first]
  exact xy

theorem neighbor {n : Nat} (G : Graph n) (f : Fin 7 ↪ Fin n) (S : Finset (Fin n))
    (out : ∀ z∈S,z∉Set.range f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) (large : 6≤(highSet G f S).card)
    {x y z : Fin n} (hx : x∈highSet G f S) (hy : y∈highSet G f S)
    (hz : z∈S) (zLow : z∉highSet G f S)
    (xz : G.adj x z=true) (zy : G.adj z y=true) : x=y := by
  classical
  by_contra contra
  have ne : x≠y := contra
  let D := highSet G f S
  let Q := (D.erase x).erase y
  have enough : 3≤Q.card := by
    have h₁ := Finset.card_erase_add_one hx
    change (D.erase x).card+1=D.card at h₁
    have yIn : y∈D.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
    have h₂ := Finset.card_erase_add_one yIn
    change Q.card+1=(D.erase x).card at h₂
    change 6≤D.card at large
    omega
  obtain ⟨U,sub,eq⟩ := Finset.exists_subset_card_eq enough
  let e := (finCongr eq.symm).trans U.equivFin.symm
  let t : Fin 3 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
  have inside (i : Fin 3) : t i∈Q := sub (e i).property
  have awayX (i : Fin 3) : t i≠x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (inside i))).1
  let t4 := (appendAnchor%) t x (fun ⟨i,h⟩=>awayX i h)
  have t4D (i : Fin 4) : t4 i∈D := by
    induction i using Fin.lastCases with
    | last => simp only [t4,anchorLast%];exact hx
    | cast j => simp only [t4,anchorOld%];exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (inside j))
  have yFresh : y∉Set.range t4 := by
    rintro ⟨i,same⟩
    induction i using Fin.lastCases with
    | last => simp only [t4,anchorLast%] at same;exact ne same
    | cast j => simp only [t4,anchorOld%] at same;exact (Finset.mem_erase.mp (inside j)).1 same
  let t5 := (appendAnchor%) t4 y yFresh
  have t5D (i : Fin 5) : t5 i∈D := by
    induction i using Fin.lastCases with
    | last => simp only [t5,anchorLast%];exact hy
    | cast j => simp only [t5,anchorOld%];exact t4D j
  have zFresh : z∉Set.range t5 := fun ⟨i,h⟩=>zLow (h ▸ t5D i)
  let g := (appendAnchor%) t5 z zFresh
  have go (i : Fin 6) (before : i≠5) : g i∈D := by
    induction i using Fin.lastCases with
    | last => exact (before rfl).elim
    | cast j => simp only [g,anchorOld%];exact t5D j
  have clean (i : Fin 6) : g i∉Set.range f := by
    by_cases fin : i=5
    · rw [fin,show (5:Fin 6)=Fin.last 5 from rfl]
      simp only [g,anchorLast%]
      exact out z hz
    exact out _ (Finset.mem_of_mem_filter _ (go i fin))
  have gx : g 3=x := by change g (Fin.last 3).castSucc.castSucc=x;simp only [g,anchorOld%,t5,anchorOld%,t4,anchorLast%]
  have gy : g 4=y := by change g (Fin.last 4).castSucc=y;simp only [g,anchorOld%,t5,anchorLast%]
  have gz : g 5=z := by change g (Fin.last 5)=z;simp only [g,anchorLast%]
  have high : (attachments G f x).card=6 := (Finset.mem_filter.mp hx).2
  refine avoid (closes G f clique true g clean (attachments G f x) high ?_ ?_)
  · intro i h
    have before : i≠5 := h.resolve_left (by decide)
    exact le_of_eq (common G f S out clique avoid large hx (go i before))
  intro a b permit
  change (a=3 ∧ b=5) ∨ (a=5 ∧ b=4) at permit
  rcases permit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [gx,gz]
    exact xz
  rw [gz,gy]
  exact zy

#print axioms stable
#print axioms neighbor
end Erdos556External.C13CliqueSevenHighSparsity
