module
import all C13CliqueSevenTripleTypes

/-! Christian Hissibini, private. Each mixed pair-group has at most
two exterior vertices, by explicit paths from its two endpoint anchors. -/
namespace Erdos556External.C13CliqueSevenMixedCaps

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueSevenOffRows C13CliqueSevenBandPaths C13CliqueSevenPairCertificates
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

private theorem three_incompatible (M : Shortest G f 5) (long : 11≤M.length)
    (x : Fin 3 ↪ Fin n) (clean : ∀ i,x i∉Set.range f) (off : ∀ i,x i∉Set.range M.route.path.vertex)
    (u : Fin 10) (notFirst : u≠0) (notLast : u≠9)
    (has : ∀ i : Fin 3,∀ j : Fin 10,j=0 ∨ j=u ∨ j=9 → bandIndex M.length j∈slots M (x i))
    (live : 0<(attachments G f (x 2)).card) : False := by
  classical
  let contact (_ : Fin 3) (j : Fin 10) := decide (j=0 ∨ j=u ∨ j=9)
  let outer (_ _ : Fin 3) := false
  have known (i : Fin 3) (j : Fin 10) (on : contact i j=true) :
      bandIndex M.length j∈slots M (x i) := has i j (of_decide_eq_true on)
  have noOuter : ∀ i j,outer i j=true→G.adj (x i) (x j)=true := by simp [outer]
  obtain ⟨v,touch⟩ := Finset.card_pos.mp live
  let w1 : Fin 6→Fin 10⊕Fin 3 := ![.inl 0,.inr 0,.inl u,.inr 1,.inl 9,.inr 2]
  let w2 : Fin 6→Fin 10⊕Fin 3 := ![.inl 9,.inr 0,.inl 0,.inr 1,.inl u,.inr 2]
  have once1 : Function.Injective w1 := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [w1,notFirst,notFirst.symm,notLast,notLast.symm] at eq ⊢ <;> omega
  have once2 : Function.Injective w2 := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [w2,notFirst,notFirst.symm,notLast,notLast.symm] at eq ⊢ <;> omega
  have steps1 (i : Fin 5) : edge contact outer (w1 i.castSucc) (w1 i.succ)=true := by
    fin_cases i <;> simp [w1,edge,contact]
  have steps2 (i : Fin 5) : edge contact outer (w2 i.castSucc) (w2 i.succ)=true := by
    fin_cases i <;> simp [w2,edge,contact]
  by_cases same : v=M.route.a
  · have distinct : M.route.b≠v := fun eq=>M.route.distinct (same.symm.trans eq.symm)
    exact excludes M long x clean off contact outer known noOuter (by decide : 5≤5) (by omega)
      w2 once2 steps2 M.route.b v distinct
      (by change G.adj (vertex M long x (Sum.inl 9)) (f M.route.b)=true;rw [last_band];exact M.route.last)
      (attached touch)
  exact excludes M long x clean off contact outer known noOuter (by decide : 5≤5) (by omega)
    w1 once1 steps1 M.route.a v (Ne.symm same)
    (by change G.adj (vertex M long x (Sum.inl 0)) (f M.route.a)=true;rw [first_band];exact M.route.first)
    (attached touch)

private theorem plain_cap (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (live : ∀ z∈W,0<(attachments G f z).card)
    (u : Fin 10) (notFirst : u≠0) (notLast : u≠9) (plain : Pattern)
    (req : ∀ j : Fin 10,j=0 ∨ j=u ∨ j=9→j∈bandSlots plain) :
    (W.filter (fun z=>Matches M z plain)).card≤2 := by
  classical
  by_contra! many
  let D := W.filter (fun z=>Matches M z plain)
  change 2 < D.card at many
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq (show 3≤D.card by omega)
  let e := (finCongr eq.symm).trans S.equivFin.symm
  let x : Fin 3 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
  have mem (i : Fin 3) : x i∈D := sub (e i).property
  have covered (i : Fin 3) : x i∈W := (Finset.mem_filter.mp (mem i)).1
  exact three_incompatible M long x (fun i=>out _ (covered i)) (fun i=>off _ (covered i))
    u notFirst notLast (fun i j here=>(Finset.mem_filter.mp (mem i)).2 j (req j here)) (live _ (covered 2))

private theorem group (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (live : ∀ z∈W,0<(attachments G f z).card)
    {exception plain : Pattern} (same : Certificate exception exception)
    (mixed : Certificate exception plain)
    (u : Fin 10) (notFirst : u≠0) (notLast : u≠9)
    (req : ∀ j : Fin 10,j=0 ∨ j=u ∨ j=9→j∈bandSlots plain) :
    (W.filter (fun z=>Matches M z exception ∨ Matches M z plain)).card≤2 := by
  classical
  by_cases first : ∃ z∈W,Matches M z exception
  · obtain ⟨z,zW,zType⟩ := first
    have subset : W.filter (fun x=>Matches M x exception ∨ Matches M x plain)⊆{z} := by
      intro x hx
      obtain ⟨xW,xType⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_singleton.mpr
      have equals : z=x := by
        rcases xType with exceptional|regular
        · exact incompatible same M long (out _ zW) (out _ xW) (off _ zW) (off _ xW) zType exceptional
        exact incompatible mixed M long (out _ zW) (out _ xW) (off _ zW) (off _ xW) zType regular
      exact equals.symm
    exact (Finset.card_le_card subset).trans (by simp)
  have subset : W.filter (fun z=>Matches M z exception ∨ Matches M z plain)⊆
      W.filter (fun z=>Matches M z plain) := by
    intro z hz
    obtain ⟨mem,one⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem,one.resolve_left (fun h=>first ⟨z,mem,h⟩)⟩
  exact (Finset.card_le_card subset).trans (plain_cap M long W out off live u notFirst notLast plain req)

theorem bounds (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (live : ∀ z∈W,0<(attachments G f z).card) :
    (W.filter (fun z=>Matches M z .left018 ∨ Matches M z .left019)).card≤2 ∧
    (W.filter (fun z=>Matches M z .left029 ∨ Matches M z .left129)).card≤2 ∧
    (W.filter (fun z=>Matches M z .right189 ∨ Matches M z .right089)).card≤2 ∧
    (W.filter (fun z=>Matches M z .right079 ∨ Matches M z .right078)).card≤2 := by
  have leftOne := group M long W out off live left018Unique left018Mixed 1
    (by decide) (by decide) (by decide +kernel)
  have leftTwo := group M long W out off live left129Unique left129Mixed 2
    (by decide) (by decide) (by decide +kernel)
  have rightOne := group M long W out off live right189Unique right189Mixed 8
    (by decide) (by decide) (by decide +kernel)
  have rightTwo := group M long W out off live right078Unique right078Mixed 7
    (by decide) (by decide) (by decide +kernel)
  exact ⟨leftOne,by simpa only [or_comm] using leftTwo,rightOne,by simpa only [or_comm] using rightTwo⟩

#print axioms bounds
end Erdos556External.C13CliqueSevenMixedCaps
