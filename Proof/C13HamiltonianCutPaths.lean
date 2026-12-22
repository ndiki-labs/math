module
public meta import Lean.PrivateName
import all C13HamiltonianCutPruning
import all C13BrandtBalancedRemainder

/-! Christian Hissibini, private. Exact prescribed paths on the
small retained cuts used for Hamiltonian descent at length thirteen. -/
namespace Erdos556External.C13HamiltonianCutPaths

open RamseyC12 C12ShortCircumference C13HamiltonianCutPruning
open C12SpokeNormalization (idx idx_bijection)
open C13BrandtDirectedTour (Tour spanning missing)
set_option autoImplicit false

macro "subsetFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtBalancedRemainder name.getId))

private theorem labelSubset {n k : Nat} (S : Finset (Fin n)) (size : S.card=k) :
    ∃ f : Fin k↪Fin n,∀ i,f i∈S := by
  classical
  let e : Fin k ≃ ↥S :=
    (finCongr ((Fintype.card_coe S).trans size).symm).trans (Fintype.equivFin _).symm
  exact ⟨e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i=>(e i).property⟩

private theorem cover_budget {n a b : Nat} (G : Graph n) {X Y : Finset (Fin n)}
    (A : Fin a↪Fin n) (B : Fin b↪Fin n) (hA : ∀ i,A i∈X) (hB : ∀ i,B i∈Y) :
    ((Finset.univ : Finset (Fin a × Fin b)).filter (fun p=>G.adj (A p.1) (B p.2)=false)).card≤
      (holes (relation G) X Y).card := by
  classical
  let emb : (Fin a × Fin b)↪(Fin n × Fin n) :=
    ⟨fun p=>(A p.1,B p.2),fun p q eq=>
      Prod.ext (A.injective (congrArg Prod.fst eq)) (B.injective (congrArg Prod.snd eq))⟩
  let T := (Finset.univ : Finset (Fin a × Fin b)).filter (fun p=>G.adj (A p.1) (B p.2)=false)
  have sub : T.map emb⊆holes (relation G) X Y := by
    intro p mem
    obtain ⟨ij,inT,rfl⟩ := Finset.mem_map.mp mem
    exact hole_iff.mpr ⟨hA ij.1,hB ij.2,fun h=>Bool.false_ne_true ((Finset.mem_filter.mp inT).2.symm.trans h)⟩
  simpa only [T,Finset.card_map] using Finset.card_le_card sub

theorem opposite {n : Nat} (G : Graph n) (A B : Finset (Fin n))
    (apart : Disjoint A B) (room : 6≤A.card) (counts : A.card=B.card)
    (credits : (holes (relation G) A B).card+2≤A.card)
    (x y : Fin n) (hx : x∈A) (hy : y∈B) : Nonempty ((relation G).SimplePath 11 x y) := by
  classical
  obtain ⟨L,lSub,R,rSub,lSix,rSix,xL,yR,low⟩ :=
    balanced_six (relation G) A B room counts credits x y hx hy
  obtain ⟨U,u0,withinL⟩ := (subsetFact% Erdos556External.C13BrandtBalancedRemainder.rooted_subset) L x xL (by omega : 5+1≤L.card)
  obtain ⟨V,v0,withinR⟩ := (subsetFact% Erdos556External.C13BrandtBalancedRemainder.rooted_subset) R y yR (by omega : 5+1≤R.card)
  have separate : Disjoint (Set.range U) (Set.range V) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,h⟩
    exact Finset.disjoint_left.mp apart (lSub (withinL i)) (h ▸ rSub (withinR j))
  have cap := cover_budget G U V withinL withinR
  have few : (C13BrandtPrescribedBipartite.absent G U V).card+1≤5 := by
    change (C13BrandtPrescribedBipartite.absent G U V).card≤_ at cap
    omega
  have result := C13BrandtPrescribedBipartite.from_zero G U V separate few
  rwa [u0,v0] at result

private theorem matched {n : Nat} (G : Graph n) (A B : Fin 5↪Fin n)
    (cap : (C13BrandtPrescribedBipartite.absent G A B).card≤3) :
    ∃ s : Fin 5,∀ i : Fin 5,G.adj (A i) (B (idx s i))=true := by
  classical
  by_contra! no
  let failure (s : Fin 5) := Classical.choose (no s)
  have off (s : Fin 5) := Classical.choose_spec (no s)
  let f (s : Fin 5) := (failure s,idx s (failure s))
  have injective : Function.Injective f := by
    intro i j eq
    have first : failure i=failure j := congrArg Prod.fst eq
    have second : idx i (failure i)=idx j (failure j) := congrArg Prod.snd eq
    rw [←first] at second
    have commute (x y : Fin 5) : idx x y=idx y x := by
      apply Fin.ext
      change (x.val+y.val)%5=(y.val+x.val)%5
      rw [Nat.add_comm]
    rw [commute i,commute j] at second
    exact (idx_bijection (failure i)).1 second
  have inc : Finset.univ.map (⟨f,injective⟩ : Fin 5↪Fin 5×Fin 5)⊆
      C13BrandtPrescribedBipartite.absent G A B := by
    intro p hp
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_false_of_ne_true (off s)⟩
  have counting := Finset.card_le_card inc
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at counting
  omega

theorem same {n : Nat} (G : Graph n) (A B : Finset (Fin n))
    (apart : Disjoint A B) (room : 6≤A.card) (counts : A.card=B.card)
    (credits : (holes (relation G) A B).card+2≤A.card)
    (x y : Fin n) (hx : x∈A) (hy : y∈A) (different : x≠y) :
    Nonempty ((relation G).SimplePath 10 x y) := by
  classical
  obtain ⟨V,bSub,bSize,low⟩ := right_five (relation G) A B (by omega) (by omega)
  have remove : (A.erase y).card=A.card-1 := Finset.card_erase_of_mem hy
  obtain ⟨L,l0,onL⟩ := (subsetFact% Erdos556External.C13BrandtBalancedRemainder.rooted_subset)
    (A.erase y) x (Finset.mem_erase.mpr ⟨different,hx⟩) (by omega : 4+1≤(A.erase y).card)
  obtain ⟨R,onR⟩ := labelSubset V bSize
  have away (i : Fin 5) : L i≠y := (Finset.mem_erase.mp (onL i)).1
  have lIn (i : Fin 5) : L i∈A := (Finset.mem_erase.mp (onL i)).2
  have bound := cover_budget G L R lIn onR
  obtain ⟨s,allMatched⟩ := matched G L R (bound.trans low)
  let Q := (Equiv.ofBijective (idx s) (idx_bijection s)).toEmbedding.trans R
  have paired (i : Fin 5) : (relation G).Adj (L i) (Q i) := allMatched i
  have homeQ (i : Fin 5) : Q i∈V := onR (idx s i)
  let D (i : Fin 5) := if i=0 then y else L i
  have dInject : Function.Injective D := by
    intro i j eq
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp only [D,hi,hj,ite_true,ite_false] at eq
    · exact hi.trans hj.symm
    · exact (away j eq.symm).elim
    · exact (away i eq).elim
    exact L.injective eq
  let target : Fin 5↪Fin n := ⟨D,dInject⟩
  have targetIn (i : Fin 5) : target i∈A := by
    change (if i=0 then y else L i)∈A
    split
    · exact hy
    exact lIn i
  let arc (i j : Fin 5) := G.adj (Q i) (target j)
  have errorsBound : (missing arc Finset.univ).card≤3 := by
    let link : (Fin 5×Fin 5)↪(Fin n×Fin n) := ⟨fun ij=>(target ij.2,Q ij.1),fun p q eq=>
      Prod.ext (Q.injective (congrArg Prod.snd eq)) (target.injective (congrArg Prod.fst eq))⟩
    have sub : (missing arc Finset.univ).map link⊆holes (relation G) A V := by
      intro p hp
      obtain ⟨ij,mem,rfl⟩ := Finset.mem_map.mp hp
      have absent := (Finset.mem_filter.mp mem).2.2
      exact hole_iff.mpr ⟨targetIn ij.2,homeQ ij.1,fun edge=>
        Bool.false_ne_true (absent.symm.trans ((relation G).symmetric edge))⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_map] at count
    omega
  obtain ⟨T⟩ := spanning arc (Finset.univ : Finset (Fin 5)) (by simpa using (show (missing arc Finset.univ).card+2≤5 by omega))
  have sEq : T.size=5 := by simpa using T.order_eq
  cases T with
  | mk size equal T cover links =>
    change size=5 at sEq
    clear equal
    subst size
    obtain ⟨root,start⟩ : ∃ i,T i=0 := by
      have h : (0 : Fin 5) ∈ Set.range T := by rw [cover];simp
      exact h
    let order (i : Fin 5) := T (idx root i)
    have once : Function.Injective order := T.injective.comp (idx_bijection root).1
    have first : order 0=0 := by
      exact (congrArg T (show idx root 0=root from Fin.ext (by exact Nat.mod_eq_of_lt root.isLt))).trans start
    have trace (i : Fin 5) : arc (order i) (order (Erdos556.next i))=true := by
      have rotating : ∀ a b : Fin 5,idx a (Erdos556.next b)=Erdos556.next (idx a b) := by decide +kernel
      change arc (T (idx root i)) (T (idx root (Erdos556.next i)))=true
      rw [rotating]
      exact links _
    let lab (i : Fin 10) : Fin 5 := ⟨i.val/2,by omega⟩
    let f (i : Fin 10) := if i.val%2=0 then L (order (lab i)) else Q (order (lab i))
    let route : Fin 11→Fin n := Fin.lastCases y f
    have dis (a b : Fin 5) : L a≠Q b :=
      fun eq=>Finset.disjoint_left.mp apart (lIn a) (eq.symm ▸ bSub (homeQ b))
    have fInject : Function.Injective f := by
      intro i j eq
      by_cases evenI : i.val%2=0 <;> by_cases evenJ : j.val%2=0 <;>
        simp only [f,evenI,evenJ,ite_true,ite_false] at eq
      · have same := congrArg Fin.val (once (L.injective eq))
        change i.val/2=j.val/2 at same
        exact Fin.ext (by omega)
      · exact (dis _ _ eq).elim
      · exact (dis _ _ eq.symm).elim
      have same := congrArg Fin.val (once (Q.injective eq))
      change i.val/2=j.val/2 at same
      exact Fin.ext (by omega)
    have fAway (i : Fin 10) : f i≠y := by
      dsimp only [f]
      split
      · exact away _
      exact fun eq=>Finset.disjoint_left.mp apart hy (eq ▸ bSub (homeQ (order (lab i))))
    have routeOnce : Function.Injective route := by
      intro i j eq
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · exact (fAway _ (by simpa only [route,Fin.lastCases_last,Fin.lastCases_castSucc] using eq.symm)).elim
      · exact (fAway _ (by simpa only [route,Fin.lastCases_last,Fin.lastCases_castSucc] using eq)).elim
      exact congrArg Fin.castSucc (fInject (by simpa only [route,Fin.lastCases_last,Fin.lastCases_castSucc] using eq))
    refine ⟨⟨route,routeOnce,?_,by exact Fin.lastCases_last,?_⟩⟩
    · change L (order 0)=x
      rw [first,l0]
    intro i
    induction i using Fin.lastCases with
    | last =>
      have here := trace (Fin.last 4)
      have advance : Erdos556.next (Fin.last 4)=0 := by decide
      have finish : (Fin.last 9).succ=Fin.last 10 := rfl
      rw [advance,first] at here
      change G.adj (Q (order (Fin.last 4))) (target 0)=true at here
      rw [finish]
      simp only [route,Fin.lastCases_last,Fin.lastCases_castSucc]
      change (relation G).Adj (Q (order (Fin.last 4))) y
      exact here
    | cast i =>
      have nextI : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
      rw [nextI]
      simp only [route,Fin.lastCases_castSucc]
      by_cases even : i.val%2=0
      · have odd : i.succ.val%2≠0 := by change (i.val+1)%2≠0;omega
        have eq : lab i.castSucc=lab i.succ := Fin.ext (by change i.val/2=(i.val+1)/2;omega)
        simpa only [f,show i.castSucc.val%2=0 from even,odd,ite_true,ite_false,eq] using paired (order (lab i.succ))
      have odd : i.succ.val%2=0 := by change (i.val+1)%2=0;omega
      have advance : lab i.succ=Erdos556.next (lab i.castSucc) := Fin.ext (by
        change (i.val+1)/2=(i.val/2+1)%5
        rw [Nat.mod_eq_of_lt (by have := i.isLt;omega)]
        omega)
      have notZero : order (lab i.succ)≠0 := fun eq=>by
        have h := congrArg Fin.val (once (eq.trans first.symm))
        change (i.val+1)/2=0 at h
        omega
      have h := trace (lab i.castSucc)
      rw [←advance] at h
      change G.adj (Q (order (lab i.castSucc))) (target (order (lab i.succ)))=true at h
      rw [show target (order (lab i.succ))=L (order (lab i.succ)) from ite_eq_right notZero] at h
      change (relation G).Adj (Q (order (lab i.castSucc))) (L (order (lab i.succ))) at h
      simpa only [f,show i.castSucc.val%2≠0 from even,odd,ite_true,ite_false] using h

#print axioms opposite
#print axioms same
end Erdos556External.C13HamiltonianCutPaths
