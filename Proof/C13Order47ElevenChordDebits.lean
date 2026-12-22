module
import all C13Order45MaxChord

/-! Pairs of chords can shorten an eleven-edge return even when the
crossing test by itself does not use both shortcuts. -/
namespace Erdos556External.C13Order47ElevenChordDebits

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (threshold)
open C13SmallCliqueChordCap (present pathSet)
open C13Order45MaxChord (Pick candidates)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false

def relevant (c : Nat) : Prop := c=10 ∨ c=11 ∨ c=17 ∨ c=18 ∨ c=25
instance (c : Nat) : Decidable (relevant c) := by unfold relevant;infer_instance

private def groups : Nat → List (List Nat)
  | 10 => [[0], [1], [2, 8], [3, 9], [10], [17]]
  | 11 => [[0], [1], [2, 8], [3, 9], [4, 10], [11], [18, 32]]
  | 17 => [[0], [1], [8], [9, 24], [10, 16], [17]]
  | 18 => [[0], [1, 16], [2, 8], [9], [10, 25], [11, 17], [18]]
  | 25 => [[0], [1, 16], [4, 8], [9], [17, 32], [18, 24], [25]]
  | _ => []

def cap (c : Nat) : Nat := (groups c).length

private def routes : List ((Nat × Nat) × List (Fin 12)) := [
    ((1, 16), [0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 11]),
    ((2, 8), [0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 11]),
    ((3, 9), [0, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11]),
    ((4, 8), [0, 7, 6, 5, 4, 3, 2, 1, 11]),
    ((4, 10), [0, 7, 6, 5, 4, 3, 2, 1, 9, 10, 11]),
    ((9, 24), [0, 1, 10, 9, 8, 7, 6, 5, 4, 3, 11]),
    ((10, 16), [0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 11]),
    ((10, 25), [0, 1, 9, 8, 7, 6, 5, 4, 3, 10, 11]),
    ((11, 17), [0, 1, 8, 7, 6, 5, 4, 3, 2, 10, 11]),
    ((17, 32), [0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 11]),
    ((18, 24), [0, 1, 2, 9, 8, 7, 6, 5, 4, 3, 11]),
    ((18, 32), [0, 1, 2, 9, 8, 7, 6, 5, 4, 11])]

private def left (c : Nat) : Fin 12 := ⟨(c/8)%12,by omega⟩
private def right (c : Nat) : Fin 12 := ⟨11-c%8,by omega⟩
private def StraightOrChord (x y : Nat) (i j : Fin 12) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
  (i=left x ∧ j=right x) ∨ (j=left x ∧ i=right x) ∨
  (i=left y ∧ j=right y) ∨ (j=left y ∧ i=right y)
private instance (x y : Nat) (i j : Fin 12) : Decidable (StraightOrChord x y i j) := by
  unfold StraightOrChord
  infer_instance

private def valid (p : (Nat × Nat) × List (Fin 12)) : Prop :=
  let w := p.2
  let k := w.length-1
  8≤k ∧ k≤10 ∧ w.Nodup ∧ w.getD 0 0=0 ∧ w.getD k 0=11 ∧
  ∀ i : Fin k,StraightOrChord p.1.1 p.1.2 (w.getD i.val 0) (w.getD (i.val+1) 0)
private instance (p : (Nat × Nat) × List (Fin 12)) : Decidable (valid p) := by
  unfold valid
  infer_instance

private theorem certified : routes.all (fun p=>decide (valid p))=true := by decide +kernel
private def checked (c : Nat) : Bool :=
  (candidates 8 11 c).all (fun x=>(groups c).any (fun group=>group.contains x)) &&
  (groups c).all (fun group=>group.all (fun x=>group.all (fun y=>
    x==y || routes.any (fun r=>r.1==(min x y,max x y)))))
private theorem partition : ∀ c : Fin 64,relevant c.val → checked c.val=true := by decide +kernel

private theorem shortcut {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (eleven : T.route.length=11) {x y : Nat} (hx : x∈present T) (hy : y∈present T)
    {w : List (Fin 12)} (good : valid ((x,y),w)) : False := by
  let M := T.route
  let P := M.route.path
  let k := w.length-1
  have time : M.length=11 := eleven
  let lift (i : Fin 12) : Fin (M.length+1) := Fin.cast (by omega) i
  have liftInjective : Function.Injective lift := Fin.cast_injective _
  have chord {c : Nat} (hc : c∈present T) :
      G.adj (P.vertex (lift (left c))) (P.vertex (lift (right c)))=true := by
    have hit := (Finset.mem_filter.mp hc).2.2
    let oldL := (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.left) T c
    let oldR := (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.right) T c
    change G.adj (P.vertex oldL) (P.vertex oldR)=true at hit
    have l : lift (left c)=oldL := by
      apply Fin.ext
      change (c/8)%12=(c/8)%(M.length+1)
      rw [time]
    have r : lift (right c)=oldR := by
      apply Fin.ext
      change 11-c%8=M.length-c%8
      rw [time]
    rwa [l,r]
  have follow {i j : Fin 12} (h : i.val+1=j.val) :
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
    rw [good.2.2.2.2.1,show lift 11=Fin.last M.length from Fin.ext time.symm]
    exact P.last
  let Q : (relation G).SimplePath k M.route.x M.route.y := ⟨f,injective,first,last,step⟩
  have early : threshold T.a≤k := by rw [four];exact good.1
  have late : k≤10 := good.2.1
  have done := M.minimal k early ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,
    M.route.first,M.route.last,Q,fun z=>M.route.exterior (lift (w.getD z.val 0))⟩
  omega

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) (four : T.a=1)
    (eleven : T.route.length=11) (shape : relevant P.code) :
    G.edgeCountIn (pathSet T).toList≤11+cap P.code := by
  classical
  have short : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  let Gp := (groups P.code).toFinset
  let S (L : List Nat) := L.toFinset∩present T
  have report := Bool.and_eq_true_iff.mp (partition ⟨P.code,short⟩ shape)
  have coverage : present T ⊆ Gp.biUnion S := by
    intro x hx
    have candidate := C13Order45MaxChord.allCandidates P hx
    rw [eleven,show threshold T.a=8 by rw [four];decide] at candidate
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
    exact (shortcut T four eleven a b fact).elim
  have count := (Finset.card_le_card coverage).trans Finset.card_biUnion_le
  have bound := Finset.sum_le_sum (s:=Gp) groupCap
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  have chords : (present T).card≤cap P.code := count.trans (bound.trans (List.toFinset_card_le _))
  simpa only [eleven] using C13SmallCliqueChordCap.paidWith T (cap P.code) chords

#print axioms paid
end Erdos556External.C13Order47ElevenChordDebits
