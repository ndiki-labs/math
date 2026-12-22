module
public meta import Lean.PrivateName
import all C13TwoPentagonEars

/-! Christian Hissibini, private. Two cuts of size at least nine incident
to one pentagon supply two disjoint ears of length five. -/
namespace Erdos556External.C13NineEdgePentagonCuts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonCutMatching (count symmetric)
open C13PentagonAlignment (pair consecutive)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "eightContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonEightContacts name.getId))

private def along (a : Fin 5) (reverse : Bool) (i : Fin 4) : Fin 5 :=
  cycleStep a (if reverse then 3-i.val else i.val)

private theorem once : ∀ a rev,Function.Injective (along a rev) := by decide +kernel
private theorem steps : ∀ a rev (i : Fin 3),
    consecutive (along a rev i.castSucc) (along a rev i.succ)=true := by decide +kernel
private theorem forwardEnds : ∀ a,along a false 0=a ∧ along a false 3=cycleStep a 3 := by decide +kernel
private theorem reverseEnds : ∀ a,along a true 0=cycleStep a 3 ∧ along a true 3=a := by decide +kernel

private theorem edge {n : Nat} {G : Graph n} (S : Rim G 5) {a b : Fin 5}
    (near : consecutive a b=true) : (relation G).Adj (S.vertices a) (S.vertices b) := by
  unfold consecutive at near
  rcases Bool.or_eq_true_iff.mp near with forward | backward
  · exact S.follows a b (congrArg Fin.val (beq_iff_eq.mp forward).symm)
  exact (relation G).symmetric (S.follows b a (congrArg Fin.val (beq_iff_eq.mp backward).symm))

private theorem recruit {n : Nat} (G : Graph n) (R S : Rim G 5) (shorter : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (i : Fin 5)
    (start : (touches S (R.vertices i)).card=2)
    (finish : (touches S (R.vertices (cycleStep i 1))).card=2) :
    ∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
  have outsideR (j : Fin 5) : outside S (R.vertices j) := fun k same=>
    Set.disjoint_left.mp apart.symm ⟨k,same⟩ ⟨j,rfl⟩
  obtain ⟨a,ha⟩ := (eightContact% Erdos556External.C13PentagonEightContacts.row_pair)
    G S shorter (outsideR i) start
  obtain ⟨b,hb⟩ := (eightContact% Erdos556External.C13PentagonEightContacts.row_pair)
    G S shorter (outsideR (cycleStep i 1)) finish
  have build (j : Fin 5) (rev : Bool)
      (left : along j rev 0∈touches S (R.vertices i))
      (right : along j rev 3∈touches S (R.vertices (cycleStep i 1))) :
      ∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
    let path : Fin 4 ↪ Fin n := ⟨S.vertices ∘ along j rev,S.vertices.injective.comp (once j rev)⟩
    have first : (relation G).Adj (R.vertices i) (path 0) :=
      (relation G).symmetric ((touches_iff S _ _).mp left)
    have last : (relation G).Adj (path 3) (R.vertices (cycleStep i 1)) :=
      (touches_iff S _ _).mp right
    let E : C13TwoPentagonEars.Ear R i := ⟨path,first,fun k=>edge S (steps j rev k),last⟩
    refine ⟨E,?_⟩
    intro x hx
    obtain ⟨k,atX⟩ := hx
    exact ⟨along j rev k,atX⟩
  rcases (eightContact% Erdos556External.C13PentagonEightContacts.choose_arc) a b with
    ⟨j,right,left⟩ | ⟨j,left,right⟩
  · exact build j true ((reverseEnds j).1.symm ▸ (ha ▸ left))
      ((reverseEnds j).2.symm ▸ (hb ▸ right))
  exact build j false ((forwardEnds j).1.symm ▸ (ha ▸ left))
    ((forwardEnds j).2.symm ▸ (hb ▸ right))

private theorem choices : ∀ T : Finset (Fin 5),4≤T.card →
    2≤(Finset.univ.filter (fun i=>i∈T ∧ cycleStep i 1∈T)).card := by decide +kernel

private theorem eligible {n : Nat} (G : Graph n) (R S : Rim G 5)
    (shorter : MissingShorterOdd G 5) (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices))
    (large : 9≤count R S) :
    ∃ I J : Fin 5,I≠J ∧
      (∃ E : C13TwoPentagonEars.Ear R I,Set.range E.inside⊆Set.range S.vertices) ∧
      (∃ E : C13TwoPentagonEars.Ear R J,Set.range E.inside⊆Set.range S.vertices) := by
  classical
  let T := Finset.univ.filter (fun i=>(touches S (R.vertices i)).card=2)
  have cap (i : Fin 5) : (touches S (R.vertices i)).card≤2 :=
    at_most_two_contacts G S (by decide) (by decide) shorter _ (fun j eq=>
      Set.disjoint_left.mp apart.symm ⟨j,eq⟩ ⟨i,rfl⟩)
  have pays (i : Fin 5) : (touches S (R.vertices i)).card≤1+(if i∈T then 1 else 0) := by
    have h := cap i
    by_cases eq : (touches S (R.vertices i)).card=2
    · simp [T,eq]
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right eq,Nat.add_zero]
    omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pays i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
    Finset.card_univ,Fintype.card_fin,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at all
  have filterT : Finset.univ.filter (fun i=>i∈T)=T := by ext i;simp
  rw [filterT] at all
  change count S R≤5+T.card at all
  rw [symmetric S R] at all
  have enough : 4≤T.card := by omega
  obtain ⟨i,hi,j,hj,distinct⟩ := Finset.one_lt_card.mp (show 1<_ from choices T enough)
  have available (k : Fin 5) (hk : k∈Finset.univ.filter (fun v=>v∈T ∧ cycleStep v 1∈T)) :=
    recruit G R S shorter apart k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2.1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2.2).2
  exact ⟨i,j,distinct,available i hi,available j hj⟩

theorem unique_mate {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    {i j k : Fin t} (ij : i≠j) (ik : i≠k)
    (wideJ : 9≤count (family i) (family j)) (wideK : 9≤count (family i) (family k)) : j=k := by
  by_contra different
  obtain ⟨a,_,_,⟨A,hA⟩,_⟩ := eligible G (family i) (family j) shorter (separate ij) wideJ
  obtain ⟨b,c,distinct,⟨B,hB⟩,⟨C,hC⟩⟩ := eligible G (family i) (family k) shorter (separate ik) wideK
  have use {z : Fin 5} (apart : a≠z) (E : C13TwoPentagonEars.Ear (family i) z)
      (hE : Set.range E.inside⊆Set.range (family k).vertices) : False :=
    avoid (C13TwoPentagonEars.closes G (family i) apart A E
      ((separate ij).mono_right hA) ((separate ik).mono_right hE) ((separate different).mono hA hE))
  by_cases same : a=b
  · exact use (fun h=>distinct (same.symm.trans h)) C hC
  exact use same B hB

#print axioms unique_mate
end Erdos556External.C13NineEdgePentagonCuts
