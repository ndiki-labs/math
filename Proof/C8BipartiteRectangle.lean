module
public meta import Lean.PrivateName
import all C8BipartiteTriples

/-! Christian Hissibini, private. The two eight-edge configurations
around an actual complete four-by-three rectangle. -/
namespace Erdos556External.C8BipartiteRectangle
open RamseyC9 ExteriorBlockReduction C8BipartiteTriples
open scoped Classical
set_option autoImplicit false

macro "c8OrderTwentyFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwenty name.getId))

private abbrev slots := (c8OrderTwentyFact% Erdos556External.C8OrderTwenty.slots)

private theorem slot_step (i : Fin 8) :
    (∃ j,slots i=Sum.inl j ∧ slots (Erdos556.next i)=Sum.inr j) ∨
    (∃ j,slots i=Sum.inr j ∧ slots (Erdos556.next i)=Sum.inl (j+1)) := by
  fin_cases i <;> first
  | exact Or.inl ⟨_,rfl,rfl⟩
  | exact Or.inr ⟨_,rfl,rfl⟩

private def row {T : Type} (a b c d : T) (i : Fin 4) : T :=
  [a,b,c,d][i.val]'(by simpa using i.isLt)

private theorem row_injective {T : Type} {a b c d : T} (nd : [a,b,c,d].Nodup) :
    Function.Injective (row a b c d) :=
  fun i j same=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt same)

private theorem row_mem {T : Type} (a b c d : T) (i : Fin 4) : row a b c d i∈[a,b,c,d] :=
  List.getElem_mem _

private theorem cycle_rows {n : Nat} (G : Graph n) (L R : Finset (Fin n))
    (apart : Disjoint L R) (A B : Fin 4 → Fin n)
    (onceA : Function.Injective A) (onceB : Function.Injective B)
    (left : ∀ i,A i∈L) (right : ∀ i,B i∈R)
    (along : ∀ i,G.Adj (A i) (B i)) (diagonal : ∀ i,G.Adj (A (i+1)) (B i)) :
    ContainsExact G 8 := by
  let label := Sum.elim A B
  have labels : Function.Injective label := by
    intro i j same
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (onceA same)
    · change A i=B j at same
      exact (Finset.disjoint_left.mp apart (left i) (same.symm ▸ right j)).elim
    · change B i=A j at same
      exact (Finset.disjoint_left.mp apart (left j) (same ▸ right i)).elim
    exact congrArg Sum.inr (onceB same)
  have once : Function.Injective slots :=
    fun i j hit=>(c8OrderTwentyFact% Erdos556External.C8OrderTwenty.slot_once) i j hit
  refine ⟨label ∘ slots,labels.comp once,?_⟩
  intro i
  change G.Adj (label (slots i)) (label (slots (Erdos556.next i)))
  rcases slot_step i with ⟨j,start,finish⟩|⟨j,start,finish⟩ <;> rw [start,finish]
  · exact along j
  exact G.symmetric (diagonal j)

private theorem extra {n : Nat} (S F : Finset (Fin n)) (room : F.card<S.card) :
    ∃ z∈S,z∉F := by
  by_contra! missing
  have cap := Finset.card_le_card (show S⊆F from fun y hit=>missing y hit)
  omega

private theorem choose_three {n : Nat} (S : Finset (Fin n)) (large : 3≤S.card) :
    ∃ x y z,x∈S ∧ y∈S ∧ z∈S ∧ x≠y ∧ x≠z ∧ y≠z := by
  obtain ⟨x,hx,_⟩ := extra S (∅ : Finset (Fin n)) (by simp only [Finset.card_empty];omega)
  obtain ⟨y,hy,yn⟩ := extra S {x} (by simp;omega)
  have atMost : ({x,y} : Finset (Fin n)).card≤2 :=
    (Finset.card_insert_le x {y}).trans (by simp)
  obtain ⟨z,hz,zn⟩ := extra S {x,y} (by omega)
  simp only [Finset.mem_singleton] at yn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at zn
  exact ⟨x,y,z,hx,hy,hz,Ne.symm yn,Ne.symm zn.1,Ne.symm zn.2⟩

private theorem choose_other_two {n : Nat} (S : Finset (Fin n))
    (a : Fin n) (large : 3≤S.card) :
    ∃ b c,b∈S ∧ c∈S ∧ a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨b,hb,bn⟩ := extra S {a} (by simp;omega)
  have atMost : ({a,b} : Finset (Fin n)).card≤2 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  obtain ⟨c,hc,cn⟩ := extra S {a,b} (by omega)
  simp only [Finset.mem_singleton] at bn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at cn
  exact ⟨b,c,hb,hc,Ne.symm bn,Ne.symm cn.1,Ne.symm cn.2⟩

theorem at_most_one {n : Nat} (G : Graph n) (L R A T : Finset (Fin n))
    (apart : Disjoint L R) (onLeft : A⊆L) (onRight : T⊆R)
    (wide : 4≤A.card) (length : T.card=3)
    (complete : ∀ x∈A,∀ y∈T,G.Adj x y)
    (absent : ¬ContainsExact G 8) {y : Fin n} (onR : y∈R) (fresh : y∉T) :
    (neighbors G A y).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a enter b leave
  by_contra other
  have ha := (Finset.mem_filter.mp enter).1
  have hb := (Finset.mem_filter.mp leave).1
  have ay := G.symmetric (Finset.mem_filter.mp enter).2
  have byy := G.symmetric (Finset.mem_filter.mp leave).2
  have firstRoom : ({a,b} : Finset (Fin n)).card≤2 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  obtain ⟨c,hc,cFresh⟩ := extra A {a,b} (by omega)
  have secondRoom : ({b,c} : Finset (Fin n)).card≤2 :=
    (Finset.card_insert_le b {c}).trans (by simp)
  have lastRoom : ({a,b,c} : Finset (Fin n)).card≤3 :=
    (Finset.card_insert_le a {b,c}).trans (Nat.add_le_add_right secondRoom 1)
  obtain ⟨d,hd,dFresh⟩ := extra A {a,b,c} (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at cFresh dFresh
  obtain ⟨r,s,t,hr,hs,ht,rs,rt,st⟩ := choose_three T (by omega)
  have yr : y≠r := fun h=>fresh (h.symm ▸ hr)
  have ys : y≠s := fun h=>fresh (h.symm ▸ hs)
  have yt : y≠t := fun h=>fresh (h.symm ▸ ht)
  apply absent (cycle_rows G L R apart (row a b c d) (row y r s t) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact row_injective (by simp [other,Ne.symm cFresh.1,Ne.symm cFresh.2,
      Ne.symm dFresh.1,Ne.symm dFresh.2.1,Ne.symm dFresh.2.2])
  · exact row_injective (by simp [yr,ys,yt,rs,rt,st])
  · intro i
    have mem := row_mem a b c d i
    apply onLeft
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq <;> rw [eq]
    · exact ha
    · exact hb
    · exact hc
    exact hd
  · intro i
    have mem := row_mem y r s t i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq <;> rw [eq]
    · exact onR
    · exact onRight hr
    · exact onRight hs
    exact onRight ht
  · intro i
    fin_cases i
    · exact ay
    · exact complete _ hb _ hr
    · exact complete _ hc _ hs
    exact complete _ hd _ ht
  · intro i
    fin_cases i
    · exact byy
    · exact complete _ hc _ hr
    · exact complete _ hd _ hs
    exact complete _ ha _ ht

theorem separated {n : Nat} (G : Graph n) (L R A T : Finset (Fin n))
    (apart : Disjoint L R) (onLeft : A⊆L) (onRight : T⊆R)
    (wide : 4≤A.card) (length : T.card=3)
    (complete : ∀ x∈A,∀ y∈T,G.Adj x y)
    (absent : ¬ContainsExact G 8) {x y a r : Fin n}
    (xl : x∈L) (xa : x∉A) (yr : y∈R) (yt : y∉T)
    (ha : a∈A) (hr : r∈T) (xr : G.Adj x r) (ay : G.Adj a y) :
    ¬ G.Adj x y := by
  intro xy
  obtain ⟨b,c,hb,hc,ab,ac,bc⟩ := choose_other_two A a (by omega)
  obtain ⟨s,t,hs,ht,rs,rt,st⟩ := choose_other_two T r (by omega)
  have xb : x≠b := fun h=>xa (h.symm ▸ hb)
  have xc : x≠c := fun h=>xa (h.symm ▸ hc)
  have xaa : x≠a := fun h=>xa (h.symm ▸ ha)
  have ry : r≠y := fun h=>yt (h ▸ hr)
  have sy : s≠y := fun h=>yt (h ▸ hs)
  have ty : t≠y := fun h=>yt (h ▸ ht)
  apply absent (cycle_rows G L R apart (row x b c a) (row r s t y) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact row_injective (by simp [xb,xc,xaa,ab.symm,ac.symm,bc])
  · exact row_injective (by simp [rs,rt,st,ry,sy,ty])
  · intro i
    have mem := row_mem x b c a i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq <;> rw [eq]
    · exact xl
    · exact onLeft hb
    · exact onLeft hc
    exact onLeft ha
  · intro i
    have mem := row_mem r s t y i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq <;> rw [eq]
    · exact onRight hr
    · exact onRight hs
    · exact onRight ht
    exact yr
  · intro i
    fin_cases i
    · exact xr
    · exact complete _ hb _ hs
    · exact complete _ hc _ ht
    exact ay
  · intro i
    fin_cases i
    · exact complete _ hb _ hr
    · exact complete _ hc _ hs
    · exact complete _ ha _ ht
    exact xy

theorem contains_of_complete {n : Nat} (G : Graph n) (L R : Finset (Fin n))
    (left : 4≤L.card) (right : 4≤R.card) (apart : Disjoint L R)
    (cross : ∀ x∈L,∀ y∈R,G.Adj x y) : ContainsExact G 8 :=
  (c8OrderTwentyFact% Erdos556External.C8OrderTwenty.four_by_four) G L R left right apart cross

#print axioms at_most_one
#print axioms separated
end Erdos556External.C8BipartiteRectangle
