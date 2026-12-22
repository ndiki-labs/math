module
public meta import Lean.PrivateName
import all C13BipartiteNinePath
import all C13PentagonEightContacts

/-! Christian Hissibini, private. Two shifted eight-edge windows have
disjoint endpoint pairs. Each pair saves an attachment to a pentagon. -/
namespace Erdos556External.C13TwoTerminalWindows

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "windowContactRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

structure Windows {m : Nat} (H : RamseyC9.Graph m) where
  vertex : Fin 10 ↪ Fin m
  first : H.SimplePath 8 (vertex 0) (vertex 8)
  second : H.SimplePath 8 (vertex 1) (vertex 9)

theorem recruit {m : Nat} (H : Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,(relation H).Adj x y→part x≠part y)
    (dense : 4*m<H.edgeCount) : Nonempty (Windows (relation H)) := by
  obtain ⟨P,size,once,adjacent⟩ := C13BipartiteNinePath.recruit H part proper dense
  let atPos (i : Fin 10) := P[i.val]'(by rw [size];exact i.isLt)
  have distinct : Function.Injective atPos := by
    intro i j eq
    exact Fin.ext (once.eq_of_getElem_eq _ _ eq)
  let ordering : Fin 10 ↪ Fin m := ⟨atPos,distinct⟩
  have indexed (i : Fin 9) : (relation H).Adj (ordering i.castSucc) (ordering i.succ) :=
    List.isChain_iff_getElem.mp adjacent i.val (by have := i.isLt;omega)
  have window (start : Nat) (small : start≤1) : (relation H).SimplePath 8
      (ordering ⟨start,by omega⟩) (ordering ⟨start+8,by omega⟩) := by
    let slots (i : Fin 9) : Fin 10 := ⟨start+i.val,by have := i.isLt;omega⟩
    refine ⟨ordering ∘ slots,ordering.injective.comp ?_,rfl,rfl,?_⟩
    · intro i j eq
      have v := congrArg Fin.val eq
      change start+i.val=start+j.val at v
      exact Fin.ext (by omega)
    intro i
    let j : Fin 9 := ⟨start+i.val,by have := i.isLt;omega⟩
    have first : slots i.castSucc=j.castSucc := rfl
    have last : slots i.succ=j.succ := Fin.ext (by change start+(i.val+1)=start+i.val+1;omega)
    change (relation H).Adj (ordering (slots i.castSucc)) (ordering (slots i.succ))
    rw [first,last]
    exact indexed j
  exact ⟨⟨ordering,window 0 (by decide),window 1 (by decide)⟩⟩

theorem charge {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range r.vertices) (Set.range label))
    (W : Windows (relation (G.induced label label.injective))) :
    directed G (image r.vertices) (image label)≤2*m-2 := by
  classical
  let bill (x : Fin m) := (touches r (label x)).card
  have cap (x : Fin m) : bill x≤2 := at_most_two_contacts G r (by decide) (by decide)
    shorter _ (fun j equal=>Set.disjoint_left.mp clean ⟨j,equal⟩ ⟨x,rfl⟩)
  have cannot {x y : Fin m} (P : (relation (G.induced label label.injective)).SimplePath 8 x y) :
      bill x≤1 ∨ bill y≤1 := by
    by_contra! large
    obtain ⟨ax,ay⟩ := large
    have dx := cap x
    have dy := cap y
    have twoX : bill x=2 := by omega
    have twoY : bill y=2 := by omega
    exact avoid (C13PentagonEightContacts.closes G r label shorter clean twoX twoY P)
  have pay {x y : Fin 10} (different : x≠y) (left : bill (W.vertex x)≤1) (right : bill (W.vertex y)≤1) :
      directed G (image r.vertices) (image label)≤2*m-2 := by
    let S := (Finset.univ.erase (W.vertex x)).erase (W.vertex y)
    have ne : W.vertex y≠W.vertex x := fun h=>different (W.vertex.injective h.symm)
    have yIn : W.vertex y∈Finset.univ.erase (W.vertex x) := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
    have yEq := Finset.sum_erase_add (Finset.univ.erase (W.vertex x)) bill yIn
    have xEq := Finset.sum_erase_add Finset.univ bill (Finset.mem_univ (W.vertex x))
    have size : S.card=m-1-1 := by
      change ((Finset.univ.erase (W.vertex x)).erase (W.vertex y)).card=_
      rw [Finset.card_erase_of_mem yIn,Finset.card_erase_of_mem (Finset.mem_univ (W.vertex x))]
      simp
    have paid := Finset.sum_le_sum (s:=S) (fun v _=>cap v)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,size] at paid
    have mFit : 10≤m := by simpa using Fintype.card_le_of_injective W.vertex W.vertex.injective
    rw [(windowContactRow% Erdos556External.C13PentagonTerminalContacts.count_on)]
    change (∑ x,bill x)≤_
    change (∑ x∈S,bill x)+bill (W.vertex y)=_ at yEq
    omega
  obtain first|last := cannot W.first <;> obtain second|endPair := cannot W.second
  · exact pay (x:=0) (y:=1) (by decide) first second
  · exact pay (x:=0) (y:=9) (by decide) first endPair
  · exact pay (x:=8) (y:=1) (by decide) last second
  · exact pay (x:=8) (y:=9) (by decide) last endPair

#print axioms recruit
#print axioms charge
end Erdos556External.C13TwoTerminalWindows
