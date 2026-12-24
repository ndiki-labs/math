module
import all C13Order45MaxChord

/-! Pairs of chords can shorten a fourteen-edge return even when the
crossing test by itself does not use both shortcuts. -/
namespace Erdos556External.C13Order47TriangleFourteenChordDebits

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (threshold)
open C13SmallCliqueChordCap (present pathSet)
open C13Order45MaxChord (Pick candidates)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def relevant (c : Nat) : Prop := c∈([6, 7, 13, 14, 20, 21, 27, 28, 34, 35, 41, 42, 48, 49, 56] : List Nat)
instance (c : Nat) : Decidable (relevant c) := by unfold relevant;infer_instance

private def groups : Nat → List (List Nat)
  | 6 => [[6], [0], [3, 41], [1, 32], [5, 34], [33, 48], [2, 25, 40], [13, 24], [4, 16]]
  | 7 => [[7], [0], [34, 49], [42, 48], [1, 24], [6, 8], [35, 41, 56], [4, 33], [3, 17, 32], [14, 16], [2, 25, 40], [5, 26]]
  | 13 => [[13], [0], [1, 48], [12, 41], [4, 10], [3, 9, 32], [2, 8], [5, 20], [11, 40], [6]]
  | 14 => [[14], [0], [2, 49], [41, 56], [7, 13], [5, 8], [1, 48], [6, 21], [4, 10, 33], [3, 9, 32], [11, 40], [12, 42], [24]]
  | 20 => [[20], [0], [11, 17], [1, 16], [13, 19], [10, 48], [3, 9], [2, 8], [12, 27], [4, 18]]
  | 21 => [[21], [0], [9, 56], [12, 18], [1, 48], [14, 20], [3, 8], [13, 28], [5, 11, 17], [4, 10, 16], [2, 49], [19, 40]]
  | 27 => [[27], [0], [3, 18, 24], [9], [2, 8], [1, 16], [20, 26], [19, 34], [11, 17], [10, 25]]
  | 28 => [[28], [0], [1, 16], [4, 19, 25], [2, 8], [21, 27], [20, 35], [10, 24], [9, 56], [12, 18], [11, 17], [3, 26]]
  | 34 => [[34], [0], [10, 25], [6, 8], [26, 41], [2, 17, 32], [1, 16], [9, 24], [27, 33], [18]]
  | 35 => [[35], [0], [2, 8], [11, 26, 32], [1, 16], [28, 34], [27, 42], [3, 17], [7, 9], [10, 25], [18, 33], [19, 24]]
  | 41 => [[41], [0], [33, 48], [17, 32], [6, 8], [4, 9, 24], [1, 16], [34, 40], [5, 25], [13]]
  | 42 => [[42], [0], [18, 33], [6, 8], [7, 9], [34, 49], [1, 24], [35, 41], [10, 25, 40], [2, 17, 32], [14, 16], [5, 26]]
  | 48 => [[48], [0], [13, 24], [20, 40], [4, 8], [6, 12], [5, 11, 16], [3, 41], [2, 32]]
  | 49 => [[49], [0], [14, 16], [41, 56], [1, 40], [6, 8], [7, 13], [42, 48], [12, 17, 32], [4, 9, 24], [5, 25], [21, 33], [3]]
  | 56 => [[56], [0], [1, 48], [6, 21], [14, 20], [3, 8], [7, 13, 28], [12, 32], [4, 19, 24], [2, 49], [11, 40], [5, 10, 16]]
  | _ => []

def cap (c : Nat) : Nat := (groups c).length

private def routes : List ((Nat × Nat) × List (Fin 15)) := [
    ((1, 16), [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((1, 24), [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((1, 32), [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((1, 40), [0, 13, 12, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((1, 48), [0, 13, 12, 11, 10, 9, 8, 7, 6, 14]),
    ((2, 8), [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14]),
    ((2, 17), [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 13, 14]),
    ((2, 25), [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 13, 14]),
    ((2, 32), [0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((2, 40), [0, 12, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((2, 49), [0, 12, 11, 10, 9, 8, 7, 6, 13, 14]),
    ((3, 8), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14]),
    ((3, 9), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 13, 14]),
    ((3, 17), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 13, 14]),
    ((3, 18), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14]),
    ((3, 24), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((3, 26), [0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 12, 13, 14]),
    ((3, 32), [0, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((3, 41), [0, 11, 10, 9, 8, 7, 6, 5, 13, 14]),
    ((4, 8), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14]),
    ((4, 9), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 13, 14]),
    ((4, 10), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14]),
    ((4, 16), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((4, 18), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14]),
    ((4, 19), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 11, 12, 13, 14]),
    ((4, 24), [0, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((4, 25), [0, 10, 9, 8, 7, 6, 5, 4, 3, 13, 14]),
    ((4, 33), [0, 10, 9, 8, 7, 6, 5, 4, 13, 14]),
    ((5, 8), [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14]),
    ((5, 10), [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14]),
    ((5, 11), [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 11, 12, 13, 14]),
    ((5, 16), [0, 9, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((5, 17), [0, 9, 8, 7, 6, 5, 4, 3, 2, 13, 14]),
    ((5, 20), [0, 9, 8, 7, 6, 5, 4, 3, 2, 10, 11, 12, 13, 14]),
    ((5, 25), [0, 9, 8, 7, 6, 5, 4, 3, 13, 14]),
    ((5, 26), [0, 9, 8, 7, 6, 5, 4, 3, 12, 13, 14]),
    ((5, 34), [0, 9, 8, 7, 6, 5, 4, 12, 13, 14]),
    ((6, 8), [0, 8, 7, 6, 5, 4, 3, 2, 1, 14]),
    ((6, 12), [0, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11, 12, 13, 14]),
    ((6, 21), [0, 8, 7, 6, 5, 4, 3, 2, 9, 10, 11, 12, 13, 14]),
    ((7, 9), [0, 7, 6, 5, 4, 3, 2, 1, 13, 14]),
    ((7, 13), [0, 7, 6, 5, 4, 3, 2, 1, 9, 10, 11, 12, 13, 14]),
    ((7, 28), [0, 7, 6, 5, 4, 3, 10, 11, 12, 13, 14]),
    ((9, 24), [0, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((9, 32), [0, 1, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((9, 56), [0, 1, 13, 12, 11, 10, 9, 8, 7, 14]),
    ((10, 16), [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((10, 24), [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((10, 25), [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 13, 14]),
    ((10, 33), [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 13, 14]),
    ((10, 40), [0, 1, 12, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((10, 48), [0, 1, 12, 11, 10, 9, 8, 7, 6, 14]),
    ((11, 16), [0, 1, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((11, 17), [0, 1, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 13, 14]),
    ((11, 26), [0, 1, 11, 10, 9, 8, 7, 6, 5, 4, 3, 12, 13, 14]),
    ((11, 32), [0, 1, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((11, 40), [0, 1, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((12, 17), [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 2, 13, 14]),
    ((12, 18), [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14]),
    ((12, 27), [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 11, 12, 13, 14]),
    ((12, 32), [0, 1, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((12, 41), [0, 1, 10, 9, 8, 7, 6, 5, 13, 14]),
    ((12, 42), [0, 1, 10, 9, 8, 7, 6, 5, 12, 13, 14]),
    ((13, 19), [0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 11, 12, 13, 14]),
    ((13, 24), [0, 1, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((13, 28), [0, 1, 9, 8, 7, 6, 5, 4, 3, 10, 11, 12, 13, 14]),
    ((14, 16), [0, 1, 8, 7, 6, 5, 4, 3, 2, 14]),
    ((14, 20), [0, 1, 8, 7, 6, 5, 4, 3, 2, 10, 11, 12, 13, 14]),
    ((17, 32), [0, 1, 2, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((18, 24), [0, 1, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((18, 33), [0, 1, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 13, 14]),
    ((19, 24), [0, 1, 2, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14]),
    ((19, 25), [0, 1, 2, 11, 10, 9, 8, 7, 6, 5, 4, 3, 13, 14]),
    ((19, 34), [0, 1, 2, 11, 10, 9, 8, 7, 6, 5, 4, 12, 13, 14]),
    ((19, 40), [0, 1, 2, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((20, 26), [0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 3, 12, 13, 14]),
    ((20, 35), [0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 11, 12, 13, 14]),
    ((20, 40), [0, 1, 2, 10, 9, 8, 7, 6, 5, 14]),
    ((21, 27), [0, 1, 2, 9, 8, 7, 6, 5, 4, 3, 11, 12, 13, 14]),
    ((21, 33), [0, 1, 2, 9, 8, 7, 6, 5, 4, 13, 14]),
    ((25, 40), [0, 1, 2, 3, 13, 12, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((26, 32), [0, 1, 2, 3, 12, 11, 10, 9, 8, 7, 6, 5, 4, 14]),
    ((26, 41), [0, 1, 2, 3, 12, 11, 10, 9, 8, 7, 6, 5, 13, 14]),
    ((27, 33), [0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5, 4, 13, 14]),
    ((27, 42), [0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5, 12, 13, 14]),
    ((28, 34), [0, 1, 2, 3, 10, 9, 8, 7, 6, 5, 4, 12, 13, 14]),
    ((33, 48), [0, 1, 2, 3, 4, 13, 12, 11, 10, 9, 8, 7, 6, 14]),
    ((34, 40), [0, 1, 2, 3, 4, 12, 11, 10, 9, 8, 7, 6, 5, 14]),
    ((34, 49), [0, 1, 2, 3, 4, 12, 11, 10, 9, 8, 7, 6, 13, 14]),
    ((35, 41), [0, 1, 2, 3, 4, 11, 10, 9, 8, 7, 6, 5, 13, 14]),
    ((35, 56), [0, 1, 2, 3, 4, 11, 10, 9, 8, 7, 14]),
    ((41, 56), [0, 1, 2, 3, 4, 5, 13, 12, 11, 10, 9, 8, 7, 14]),
    ((42, 48), [0, 1, 2, 3, 4, 5, 12, 11, 10, 9, 8, 7, 6, 14])]

private def left (c : Nat) : Fin 15 := ⟨(c/8)%15,by omega⟩
private def right (c : Nat) : Fin 15 := ⟨14-c%8,by omega⟩
private def StraightOrChord (x y : Nat) (i j : Fin 15) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
  (i=left x ∧ j=right x) ∨ (j=left x ∧ i=right x) ∨
  (i=left y ∧ j=right y) ∨ (j=left y ∧ i=right y)
private instance (x y : Nat) (i j : Fin 15) : Decidable (StraightOrChord x y i j) := by
  unfold StraightOrChord
  infer_instance

private def valid (p : (Nat × Nat) × List (Fin 15)) : Prop :=
  let w := p.2
  let k := w.length-1
  9≤k ∧ k≤13 ∧ w.Nodup ∧ w.getD 0 0=0 ∧ w.getD k 0=14 ∧
  ∀ i : Fin k,StraightOrChord p.1.1 p.1.2 (w.getD i.val 0) (w.getD (i.val+1) 0)
private instance (p : (Nat × Nat) × List (Fin 15)) : Decidable (valid p) := by
  unfold valid
  infer_instance

private theorem certified : routes.all (fun p=>decide (valid p))=true := by decide +kernel
private def checked (c : Nat) : Bool :=
  (candidates 9 14 c).all (fun x=>(groups c).any (fun group=>group.contains x)) &&
  (groups c).all (fun group=>group.all (fun x=>group.all (fun y=>
    x==y || routes.any (fun r=>r.1==(min x y,max x y)))))
private theorem partition : ∀ c : Fin 64,relevant c.val → checked c.val=true := by decide +kernel

private theorem shortcut {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) {x y : Nat} (hx : x∈present T) (hy : y∈present T)
    {w : List (Fin 15)} (good : valid ((x,y),w)) : False := by
  let M := T.route
  let P := M.route.path
  let k := w.length-1
  have time : M.length=14 := length
  let lift (i : Fin 15) : Fin (M.length+1) := Fin.cast (by omega) i
  have liftInjective : Function.Injective lift := Fin.cast_injective _
  have chord {c : Nat} (hc : c∈present T) :
      G.adj (P.vertex (lift (left c))) (P.vertex (lift (right c)))=true := by
    have hit := (Finset.mem_filter.mp hc).2.2
    let oldL := (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.left) T c
    let oldR := (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.right) T c
    change G.adj (P.vertex oldL) (P.vertex oldR)=true at hit
    have l : lift (left c)=oldL := by
      apply Fin.ext
      change (c/8)%15=(c/8)%(M.length+1)
      rw [time]
    have r : lift (right c)=oldR := by
      apply Fin.ext
      change 14-c%8=M.length-c%8
      rw [time]
    rwa [l,r]
  have follow {i j : Fin 15} (h : i.val+1=j.val) :
      G.adj (P.vertex (lift i)) (P.vertex (lift j))=true := by
    let s : Fin M.length := ⟨i.val,by have := j.isLt;omega⟩
    have a : Fin.castSucc s=lift i := Fin.ext rfl
    have b : Fin.succ s=lift j := Fin.ext h
    change (relation G).Adj (P.vertex (lift i)) (P.vertex (lift j))
    simpa only [a,b] using P.consecutive s
  have step (i : Fin k) :
      G.adj (P.vertex (lift (w.getD i.val 0))) (P.vertex (lift (w.getD (i.val+1) 0)))=true := by
    rcases good.2.2.2.2.2 i with a|a|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · exact follow a
    · exact (relation G).symmetric (follow a)
    · rw [r,s];exact chord hx
    · rw [r,s];exact (relation G).symmetric (chord hx)
    · rw [r,s];exact chord hy
    · rw [r,s];exact (relation G).symmetric (chord hy)
  let f (i : Fin (k+1)) := P.vertex (lift (w.getD i.val 0))
  have injective : Function.Injective f := by
    intro i j eq
    have iBound : i.val<w.length := by have := i.isLt;have := good.1;dsimp [k] at this ⊢;omega
    have jBound : j.val<w.length := by have := j.isLt;have := good.1;dsimp [k] at this ⊢;omega
    exact Fin.ext ((good.2.2.1.getD_inj iBound jBound).mp (liftInjective (P.injective eq)))
  have first : f 0=M.route.x := by
    change P.vertex (lift (w.getD 0 0))=M.route.x
    rw [good.2.2.2.1,show lift 0=0 from Fin.ext rfl]
    exact P.first
  have last : f (Fin.last k)=M.route.y := by
    change P.vertex (lift (w.getD k 0))=M.route.y
    rw [good.2.2.2.2.1,show lift 14=Fin.last M.length from Fin.ext time.symm]
    exact P.last
  let Q : (relation G).SimplePath k M.route.x M.route.y := ⟨f,injective,first,last,step⟩
  have early : threshold T.a≤k := by rw [tri];exact good.1
  have late : k≤13 := good.2.1
  have done := M.minimal k early ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,
    M.route.first,M.route.last,Q,fun z=>M.route.exterior (lift (w.getD z.val 0))⟩
  omega

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) (tri : T.a=0)
    (length : T.route.length=14) (shape : relevant P.code) :
    G.edgeCountIn (pathSet T).toList≤14+cap P.code := by
  classical
  have short : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  let Gp := (groups P.code).toFinset
  let S (L : List Nat) := L.toFinset∩present T
  have report := Bool.and_eq_true_iff.mp (partition ⟨P.code,short⟩ shape)
  have coverage : present T ⊆ Gp.biUnion S := by
    intro x hx
    have candidate := C13Order45MaxChord.allCandidates P hx
    rw [length,show threshold T.a=9 by rw [tri];decide] at candidate
    obtain ⟨L,here,inside⟩ := List.any_eq_true.mp (List.all_eq_true.mp report.1 x candidate)
    exact Finset.mem_biUnion.mpr ⟨L,List.mem_toFinset.mpr here,
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp inside),hx⟩⟩
  have groupCap (L : List Nat) (hL : L∈Gp) : (S L).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xL,xP⟩ := Finset.mem_inter.mp hx
    obtain ⟨yL,yP⟩ := Finset.mem_inter.mp hy
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp report.2 L
      (List.mem_toFinset.mp hL)) x (List.mem_toFinset.mp xL)) y (List.mem_toFinset.mp yL)
    rcases Bool.or_eq_true_iff.mp h with eq|bad
    · exact beq_iff_eq.mp eq
    obtain ⟨⟨codes,w⟩,member,located⟩ := List.any_eq_true.mp bad
    have eq : codes=(min x y,max x y) := beq_iff_eq.mp located
    have fact := of_decide_eq_true (List.all_eq_true.mp certified (codes,w) member)
    subst codes
    have a : min x y∈present T := by
      rcases le_total x y with le|le
      · rwa [min_eq_left le]
      rwa [min_eq_right le]
    have b : max x y∈present T := by
      rcases le_total x y with le|le
      · rwa [max_eq_right le]
      rwa [max_eq_left le]
    exact (shortcut T tri length a b fact).elim
  have count := (Finset.card_le_card coverage).trans Finset.card_biUnion_le
  have bound := Finset.sum_le_sum (s:=Gp) groupCap
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  have chords : (present T).card≤cap P.code := count.trans (bound.trans (List.toFinset_card_le _))
  simpa only [length] using C13SmallCliqueChordCap.paidWith T (cap P.code) chords

#print axioms paid
end Erdos556External.C13Order47TriangleFourteenChordDebits
