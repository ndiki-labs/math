module
public meta import Lean.PrivateName
import all C8PentagonPacking

/-! Christian Hissibini, private. There is at most one exterior vertex
with two neighbours on each of two disjoint pentagons. -/
namespace Erdos556External.C8PentagonDoubleHits
open RamseyC9 ExteriorBlockReduction C8PentagonPair C8PentagonPacking
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private inductive Site
  | left (i : Fin 5)
  | right (i : Fin 5)
  | x
  | y
  deriving DecidableEq

private def adjacent (a b : Fin 5) : Prop := cycleStep a 1=b ∨ cycleStep b 1=a
private instance (a b : Fin 5) : Decidable (adjacent a b) := by unfold adjacent;infer_instance

private def allowed (l r : Fin 5) (a b : Site) : Prop :=
  match a,b with
  | .left i,.left j | .right i,.right j => adjacent i j
  | .left i,.x | .x,.left i | .right i,.x | .x,.right i => i=0 ∨ i=2
  | .left i,.y | .y,.left i => i=l ∨ i=cycleStep l 2
  | .right i,.y | .y,.right i => i=r ∨ i=cycleStep r 2
  | _,_ => False

private instance (l r : Fin 5) (a b : Site) : Decidable (allowed l r a b) := by
  cases a <;> cases b <;> unfold allowed <;> infer_instance

private def word (a b c d e f g h : Site) (i : Fin 8) : Site :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

private def valid (l r : Fin 5) (f : Fin 8 → Site) : Prop :=
  Function.Injective f ∧ ∀ i,allowed l r (f i) (f (Erdos556.next i))

private instance (l r : Fin 5) (f : Fin 8 → Site) : Decidable (valid l r f) := by
  unfold valid Function.Injective
  infer_instance

-- BEGIN WITNESSES
private def witness (l r : Fin 5) : Fin 8 → Site :=
  match l.val,r.val with
  | 0,0 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) (.right 2) .y
  | 0,1 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 4) (.right 3) .y
  | 0,2 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) (.right 2) .y
  | 0,3 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 4) (.right 3) .y
  | 0,4 => word (.left 0) (.left 1) (.left 2) .x (.right 2) (.right 3) (.right 4) .y
  | 1,0 => word (.left 0) (.left 1) (.left 2) .x (.right 0) .y (.left 3) (.left 4)
  | 1,1 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 1) (.right 0) .x
  | 1,2 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 4) (.right 0) .x
  | 1,3 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 3) (.right 2) .x
  | 1,4 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 1) (.right 0) .x
  | 2,0 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 0) .x
  | 2,1 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) .y (.left 4)
  | 2,2 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 2) .x
  | 2,3 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 0) .x
  | 2,4 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) .y (.left 4)
  | 3,0 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) (.right 2) .y
  | 3,1 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 1) (.right 0) .x
  | 3,2 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 4) (.right 0) .x
  | 3,3 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 3) (.right 2) .x
  | 3,4 => word (.left 0) (.left 1) (.left 2) (.left 3) .y (.right 1) (.right 0) .x
  | 4,0 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 0) .x
  | 4,1 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) .y (.left 4)
  | 4,2 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 2) .x
  | 4,3 => word (.left 0) (.left 1) (.left 2) (.left 3) (.left 4) .y (.right 0) .x
  | 4,4 => word (.left 0) (.left 1) (.left 2) .x (.right 0) (.right 1) .y (.left 4)
  | _,_ => word .x .x .x .x .x .x .x .x
-- END WITNESSES

private theorem checked : ∀ l r,valid l r (witness l r) := by decide +kernel

private def stepBack (a b : Fin 5) : Fin 5 := ⟨(b.val+5-a.val)%5,by omega⟩
private def rotate (start i : Fin 5) : Fin 5 := cycleStep start i.val
private theorem rotateZero : ∀ start : Fin 5,rotate start 0=start := by decide
private theorem rotateBack : ∀ a b : Fin 5,rotate a (stepBack a b)=b := by decide
private theorem rotateOne : ∀ a b : Fin 5,rotate a (cycleStep b 1)=cycleStep (rotate a b) 1 := by decide
private theorem rotateTwo : ∀ a b : Fin 5,rotate a (cycleStep b 2)=cycleStep (rotate a b) 2 := by decide

macro "pairCertified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonPair h.getId))

private theorem paired {n : Nat} (G : Graph n) (P : Pentagon G)
    (noTriangle : ¬ContainsExact G 3) (v : Fin n) (two : G.degreeIn P.list v=2) :
    ∃ a,G.Adj v (P.vertex a) ∧ G.Adj v (P.vertex (cycleStep a 2)) := by
  classical
  let present (i : Fin 5) := decide (G.Adj v (P.vertex i))
  let ns := (List.finRange 5).filter present
  have count : ns.length=2 := by
    rw [←List.countP_eq_length_filter]
    change (List.finRange 5).countP present=2
    rw [← two]
    unfold Graph.degreeIn Pentagon.list
    rw [List.countP_map]
    rfl
  have nodup : ns.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨a,b,exactList⟩ : ∃ a b,ns=[a,b] := by
    cases h : ns with
    | nil => simp [h] at count
    | cons a rest =>
      cases r : rest with
      | nil => simp [h,r] at count
      | cons b tail =>
        have empty : tail=[] := List.length_eq_zero_iff.mp (by
          rw [h,r] at count
          simp only [List.length_cons] at count
          omega)
        exact ⟨a,b,by simp [empty]⟩
  have hitA : G.Adj v (P.vertex a) := by
    have m : a∈ns := by simp [exactList]
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have hitB : G.Adj v (P.vertex b) := by
    have m : b∈ns := by simp [exactList]
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have distinct : a≠b := by simpa [exactList] using nodup
  have far : ¬adjacent a b := by
    intro near
    apply noTriangle
    rcases near with e|e
    · exact (pairCertified% Erdos556External.C8PentagonPair.triangle) G
        hitA (e ▸ P.rim a) (G.symmetric hitB)
    exact (pairCertified% Erdos556External.C8PentagonPair.triangle) G
      hitB (e ▸ P.rim b) (G.symmetric hitA)
  have spacing : ∀ a b : Fin 5,a≠b → ¬adjacent a b →
      cycleStep a 2=b ∨ cycleStep b 2=a := by decide
  rcases spacing a b distinct far with e|e
  · exact ⟨a,hitA,e.symm ▸ hitB⟩
  exact ⟨b,hitB,e.symm ▸ hitA⟩

theorem unique {n : Nat} (G : Graph n) (P Q : Pentagon G) (separate : Separate P Q)
    (noTriangle : ¬ContainsExact G 3) (noOctagon : ¬ContainsExact G 8)
    {x y : Fin n} (xP : x∉P.list) (xQ : x∉Q.list) (yP : y∉P.list) (yQ : y∉Q.list)
    (dxP : G.degreeIn P.list x=2) (dxQ : G.degreeIn Q.list x=2)
    (dyP : G.degreeIn P.list y=2) (dyQ : G.degreeIn Q.list y=2) : x=y := by
  by_contra xy
  obtain ⟨p,px,px2⟩ := paired G P noTriangle x dxP
  obtain ⟨q,qx,qx2⟩ := paired G Q noTriangle x dxQ
  obtain ⟨u,py,py2⟩ := paired G P noTriangle y dyP
  obtain ⟨v,qy,qy2⟩ := paired G Q noTriangle y dyQ
  let l := stepBack p u
  let r := stepBack q v
  let label (a : Site) : Fin n :=
    match a with
    | .left i => P.vertex (rotate p i)
    | .right i => Q.vertex (rotate q i)
    | .x => x
    | .y => y
  have exterior (z : Fin n) (R : Pentagon G) (fresh : z∉R.list) (i : Fin 5) :
      z≠R.vertex i := fun e=>fresh (List.mem_map.mpr ⟨i,List.mem_finRange _,e.symm⟩)
  have once : Function.Injective label := by
    intro a b e
    cases a <;> cases b <;> try rfl
    · exact congrArg Site.left (cycleRotation_injective p (P.once e))
    · exact False.elim (separate _ _ e)
    · exact False.elim (exterior x P xP _ e.symm)
    · exact False.elim (exterior y P yP _ e.symm)
    · exact False.elim (separate _ _ e.symm)
    · exact congrArg Site.right (cycleRotation_injective q (Q.once e))
    · exact False.elim (exterior x Q xQ _ e.symm)
    · exact False.elim (exterior y Q yQ _ e.symm)
    · exact False.elim (exterior x P xP _ e)
    · exact False.elim (exterior x Q xQ _ e)
    · exact False.elim (xy e)
    · exact False.elim (exterior y P yP _ e)
    · exact False.elim (exterior y Q yQ _ e)
    · exact False.elim (xy e.symm)
  have onRim (R : Pentagon G) (base i j : Fin 5) (edge : adjacent i j) :
      G.Adj (R.vertex (rotate base i)) (R.vertex (rotate base j)) := by
    rcases edge with e|e
    · rw [← e,rotateOne]
      exact R.rim _
    rw [← e,rotateOne]
    exact G.symmetric (R.rim _)
  have leftX (i : Fin 5) (hit : i=0 ∨ i=2) : G.Adj x (P.vertex (rotate p i)) := by
    rcases hit with rfl|rfl
    · simpa only [rotateZero] using px
    exact px2
  have rightX (i : Fin 5) (hit : i=0 ∨ i=2) : G.Adj x (Q.vertex (rotate q i)) := by
    rcases hit with rfl|rfl
    · simpa only [rotateZero] using qx
    exact qx2
  have leftY (i : Fin 5) (hit : i=l ∨ i=cycleStep l 2) : G.Adj y (P.vertex (rotate p i)) := by
    rcases hit with rfl|rfl
    · simpa only [l,rotateBack] using py
    rw [rotateTwo]
    simpa only [l,rotateBack] using py2
  have rightY (i : Fin 5) (hit : i=r ∨ i=cycleStep r 2) : G.Adj y (Q.vertex (rotate q i)) := by
    rcases hit with rfl|rfl
    · simpa only [r,rotateBack] using qy
    rw [rotateTwo]
    simpa only [r,rotateBack] using qy2
  have good (a b : Site) (hit : allowed l r a b) : G.Adj (label a) (label b) := by
    cases a <;> cases b <;> first
      | exact onRim P p _ _ hit
      | exact onRim Q q _ _ hit
      | exact leftX _ hit
      | exact rightX _ hit
      | exact leftY _ hit
      | exact rightY _ hit
      | exact G.symmetric (leftX _ hit)
      | exact G.symmetric (rightX _ hit)
      | exact G.symmetric (leftY _ hit)
      | exact G.symmetric (rightY _ hit)
      | exact hit.elim
  exact noOctagon ⟨label ∘ witness l r,once.comp (checked l r).1,fun i=>good _ _ ((checked l r).2 i)⟩

#print axioms unique
end Erdos556External.C8PentagonDoubleHits
