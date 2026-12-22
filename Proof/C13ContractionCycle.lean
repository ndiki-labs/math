module
import all C13ContractibleEdge
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Christian Hissibini, private. The circumference condition used at the
contraction step in Füredi–Kostochka–Luo–Verstraëte, §4.2. -/
namespace Erdos556External.C13ContractibleEdge

open SimpleGraph
set_option autoImplicit false

private def keep {V : Type*} (G : SimpleGraph V) (x : V) (y : ↥({x}ᶜ : Set V)) :
    (contracted G x y).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V)) →g G where
  toFun a := a.val.val
  map_rel' := by
    rintro a b ⟨_,old|⟨same,_⟩|⟨same,_⟩⟩
    · exact old
    · exact (a.property same).elim
    exact (b.property same).elim

private theorem keep_injective {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) : Function.Injective (keep G x y) :=
  fun _ _ eq=>Subtype.ext (Subtype.ext eq)

private theorem around {V : Type*} {G : SimpleGraph V} (x : V) (y : ↥({x}ᶜ : Set V))
    (edge : G.Adj x y.val) {a b : V} (P : G.Walk a b) (path : P.IsPath)
    (freeX : x∉P.support) (freeY : y.val∉P.support)
    (left : G.Adj y.val a ∨ G.Adj x a) (right : G.Adj y.val b ∨ G.Adj x b)
    (size : 1≤P.length) :
    ∃ z : V,∃ C : G.Walk z z,C.IsCycle ∧ P.length+2≤C.length := by
  have same {z : V} (fresh : z∉P.support) (head : G.Adj z a) (tail : G.Adj z b) :
      ∃ C : G.Walk z z,C.IsCycle ∧ P.length+2≤C.length := by
    let Q := P.concat tail.symm
    let C := Q.cons head
    have qPath : Q.IsPath := (Walk.isPath_concat tail.symm).mpr ⟨path,fresh⟩
    have len : C.length=P.length+2 := by simp [C,Q,Walk.length_cons,Nat.add_assoc]
    refine ⟨C,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,by omega⟩
    simpa [C] using qPath
  have cross {u v : V} (different : u≠v) (lastFree : v∉P.support)
      (firstFree : u∉P.support) (head : G.Adj u a) (tail : G.Adj v b)
      (link : G.Adj v u) :
      ∃ C : G.Walk u u,C.IsCycle ∧ P.length+2≤C.length := by
    let Q := (P.concat tail.symm).concat link
    let C := Q.cons head
    have one : (P.concat tail.symm).IsPath := (Walk.isPath_concat tail.symm).mpr ⟨path,lastFree⟩
    have fresh : u∉(P.concat tail.symm).support := by
      simp [Walk.support_concat,firstFree,different]
    have qPath : Q.IsPath := (Walk.isPath_concat link).mpr ⟨one,fresh⟩
    have len : C.length=P.length+3 := by simp [C,Q,Walk.length_cons,Nat.add_assoc]
    refine ⟨C,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,by omega⟩
    simpa [C] using qPath
  rcases left with left|left <;> rcases right with right|right
  · exact ⟨y.val,same freeY left right⟩
  · exact ⟨y.val,cross edge.ne.symm freeX freeY left right edge⟩
  · exact ⟨x,cross edge.ne freeY freeX left right edge.symm⟩
  exact ⟨x,same freeX left right⟩

private theorem incident {V : Type*} {G : SimpleGraph V} {x : V} {y a : ↥({x}ᶜ : Set V)}
    (edge : (contracted G x y).Adj y a) : G.Adj y.val a.val ∨ G.Adj x a.val := by
  rcases edge with ⟨ne,old|⟨_,fromX⟩|⟨same,_⟩⟩
  · exact Or.inl old
  · exact Or.inr fromX
  exact (ne same.symm).elim

private theorem reverse_tail {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val) {a : ↥({x}ᶜ : Set V)}
    (first : (contracted G x y).Adj y a) (R : (contracted G x y).Walk y a)
    (path : R.IsPath) (size : 2≤R.length) :
    ∃ z : V,∃ C : G.Walk z z,C.IsCycle ∧ R.length+1≤C.length := by
  cases R with
  | nil => simp at size
  | @cons _ b _ second middle =>
    have middlePath : middle.IsPath := path.of_cons
    have avoid (v : ↥({x}ᶜ : Set V)) (mem : v∈middle.support) :
        v∈({y}ᶜ : Set ↥({x}ᶜ : Set V)) := by
      have nodup : (y::middle.support).Nodup := path.support_nodup
      exact fun eq=>(List.nodup_cons.mp nodup).1 (eq ▸ mem)
    let sub := middle.induce _ avoid
    have oldPath : sub.IsPath := by
      apply Walk.IsPath.of_map (f:=(Embedding.induce _).toHom)
      simpa [sub] using middlePath
    let old := sub.map (keep G x y)
    have oldLen : old.length=middle.length := by
      rw [Walk.length_map]
      have kept := Walk.length_map (f:=(Embedding.induce _).toHom) (p:=sub)
      simpa [sub] using kept.symm
    have avoidOld (v : V) (mem : v∈old.support) : v≠x ∧ v≠y.val := by
      change v∈(sub.map (keep G x y)).support at mem
      rw [Walk.support_map] at mem
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨w.val.property,fun eq=>w.property (Subtype.ext eq)⟩
    have big : 1≤old.length := by
      rw [Walk.length_cons] at size
      omega
    obtain ⟨z,C,cycle,length⟩ := around x y edge old
      (oldPath.map (keep_injective G x y)) (fun mem=>(avoidOld _ mem).1 rfl)
      (fun mem=>(avoidOld _ mem).2 rfl) (incident second) (incident first) big
    refine ⟨z,C,cycle,?_⟩
    rw [Walk.length_cons]
    omega

private theorem at_join {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val)
    (R : (contracted G x y).Walk y y) (cycle : R.IsCycle) :
    ∃ z : V,∃ C : G.Walk z z,C.IsCycle ∧ R.length≤C.length := by
  cases R with
  | nil => exact (cycle.not_nil (by simp)).elim
  | @cons _ a _ first tail =>
    have length := cycle.three_le_length
    rw [Walk.length_cons] at length
    have tailPath : tail.IsPath := ((Walk.cons_isCycle_iff tail first).mp cycle).1
    obtain ⟨z,C,c,h⟩ := reverse_tail G x y edge first tail.reverse tailPath.reverse
      (by rw [Walk.length_reverse]; omega)
    refine ⟨z,C,c,?_⟩
    simpa [Walk.length_cons] using h

theorem lift_cycle {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val) {z : ↥({x}ᶜ : Set V)}
    (R : (contracted G x y).Walk z z) (cycle : R.IsCycle) :
    ∃ z' : V,∃ C : G.Walk z' z',C.IsCycle ∧ R.length≤C.length := by
  classical
  by_cases join : y∈R.support
  · obtain ⟨v,C,c,length⟩ := at_join G x y edge (R.rotate y join) (cycle.rotate join)
    exact ⟨v,C,c,by simpa using length⟩
  have avoid (v : ↥({x}ᶜ : Set V)) (mem : v∈R.support) :
      v∈({y}ᶜ : Set ↥({x}ᶜ : Set V)) := fun eq=>join (eq ▸ mem)
  let sub := R.induce _ avoid
  have subCycle : sub.IsCycle := by
    apply Walk.IsCycle.of_map (f:=(Embedding.induce _).toHom)
    simpa [sub] using cycle
  refine ⟨z.val,sub.map (keep G x y),subCycle.map (keep_injective G x y),?_⟩
  calc
    R.length = sub.length := by
      have kept := Walk.length_map (f:=(Embedding.induce _).toHom) (p:=sub)
      simpa [sub] using kept
    _ ≤ (sub.map (keep G x y)).length := (Walk.length_map (keep G x y) sub).ge

theorem preserves_cycle_ceiling {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) (edge : G.Adj x y.val) (k : Nat)
    (ceiling : ∀ {z : V} (C : G.Walk z z), C.IsCycle → C.length<k)
    {z : ↥({x}ᶜ : Set V)} (R : (contracted G x y).Walk z z) (cycle : R.IsCycle) :
    R.length<k := by
  obtain ⟨_,C,c,h⟩ := lift_cycle G x y edge R cycle
  exact lt_of_le_of_lt h (ceiling C c)

#check preserves_cycle_ceiling
#print axioms preserves_cycle_ceiling

end Erdos556External.C13ContractibleEdge
