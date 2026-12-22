module
import all Erdos556External.CommonNeighborExtension

namespace Erdos556External.C39P36ContactTable
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private def left (c : Nat) : Bool := decide (c%2=1)
private def right (c : Nat) : Bool := decide (c/2%2=1)
private def weight (c : Nat) : Nat := c%2+c/2%2
private def crossing (a b : Nat) : Bool := left a && right b

def mask (a b : Bool) : Nat := (if a then 1 else 0)+(if b then 2 else 0)

@[simp] private theorem left_mask (a b : Bool) : left (mask a b)=a := by
  cases a <;> cases b <;> rfl

@[simp] private theorem right_mask (a b : Bool) : right (mask a b)=b := by
  cases a <;> cases b <;> rfl

@[simp] private theorem weight_mask (a b : Bool) :
    weight (mask a b)=(if a then 1 else 0)+(if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private structure Register where
  last : Nat
  before : Nat
  third : Nat
  ab : Bool
  ba : Bool
  changed : Bool
  deriving DecidableEq

private def expected (start : Bool) : Nat := if start then 3 else 0
private def startAt (i : Nat) : Bool := decide (i%4=0)
private def expectedAt (i : Nat) : Nat := expected (startAt i)

private def Register.advance (r : Register) (c : Nat) (start : Bool) : Register :=
  ⟨c,r.last,r.before,r.ab || crossing r.last c,r.ba || crossing c r.last,
    r.changed || decide (c≠expected start)⟩

private def Register.Allowed (r : Register) (c : Nat) : Prop :=
    c<4 ∧
    ¬(left r.last=true ∧ left c=true) ∧
    ¬(right r.last=true ∧ right c=true) ∧
    ¬(left r.before=true ∧ right c=true) ∧
    ¬(right r.before=true ∧ left c=true) ∧
    ¬(left r.third=true ∧ right c=true) ∧
    ¬(right r.third=true ∧ left c=true) ∧
    ¬(r.ab=true ∧ crossing r.last c=true) ∧
    ¬(r.ba=true ∧ crossing c r.last=true)

private instance (r : Register) (c : Nat) : Decidable (r.Allowed c) := by
  unfold Register.Allowed
  infer_instance

private def stateCount : Nat := 62
private def stateData : Nat := 0x3e1e2d868b41d1e65c2a350e46471988e270ec54ca270b8d84c1e0b83c0e4d228741f060701d0a1503b190f25826030f36924520ecd622310860331308a34120603814060000
private def jumpData : Nat := 0x7cf9f247cf9f247cf9f337cf9f337cf9f1d7cf9f1d7cf9f307cf9f307c99f1d7c99f1d7cf9f2f7cf9f2f7cf9f3d7cf9f3d7cf9f1a7cf9f1a7cf9f2b7cf9f2b7cf901a7cf901a7cf1f1f7cf1f1f7cf9f287cf9f287cf9f3b7cf9f3b7ce9f397ce9f397cf9c1c7cf9c1c7cf9f377cf9f377cf9f227cf9f227cf9f367cf9f367cf9ab47cf9ab47cf9f337cf9f337cf9f197cf9f197cf99187cf99187cf9f317cf9f317cf9f307cf9f307cf9f2f7cf9f2f5ca92a45ca92a47cf9f177cf9f177cb5f167cb5f167cf9f2c7cf9f2c7cf9f2b7cf9f2b7ca9f247ca9f247ca5f287ca5f284e98f1d4e98f1d7cf92a47cf92a47cf91a27cf91a2426d01a426d01a7cf9f1f7cf9f1f7cf8f1d7cf8f1d7cf9f1c7cf9f1c7c6df1a7c6df1a7cf9f017cf9f017cf9f017cf9f007cf9f197cf9f197cf9f187cf9f187cf9f087cf9f087c0df017c0df017cf9f177cf9f177cf9f167cf9f167cf9f067cf9f067cf81017cf81017cf9f157cf9f157cf9f157cf9f147c4df127c4df127c45f107c45f107cf878e7cf878e7cf868c7cf868c7cf9f0b7cf9f0b7cf9f0b7cf9f0a7cf84887cf84887c1df067c1df060a0c1010a0c101080c1010a0c100
private def valueData : Nat := 0x5144d34945134d25144d35145134d45135135135135135144d45135135134c05135135135134c05135135155144c04d44d34945134d24d34d24d44d34934d34d24d24d34d24d34934d25135134c05134d25134d24c04d34d34c04d34934934924534d24914d34d24d44d34934d24d24d24d24d24924524914d24d24935134d25134d24c04d24d24c04924404934524534914914924914934924534d24d24d24d24d24924524914914914404d24914d24914934d24d24c04924404924514124914504924514924914524914914914914914924524914914914404914914914914404914914934924404524514124914504514504524514114514504504514504514114504914914404914504914504404514514404514114114103d145040f4514504524514114504504504504504103d040f4504504114914504914504404504504404103c04113d03d140f40f41040f4114103d14504504504504504103d040f40f40f3c045040f45040f4114504504404103c04103cf39040f3ce4103cf41040f3d040f40f40f40f40f4103d040f40f40f3c040f40f40f40f3c040f40f4114103c03d03cf39040f3ce3cf3ce3d03cf38f3cf3ce3ce3cf3ce3cf38f3ce40f40f3c040f3ce40f3ce3c03cf3cf3c03cf38f38f38e34f3ce38d3cf3ce3d03cf38f3ce3ce3ce3ce3ce38e34e38d3ce3ce38f40f3ce40f3ce3c03ce3ce3c038e34038f34e34f38d38d38e38d38f38e34f3ce3ce3ce3ce3ce38e34e38d38d38d3403ce38d3ce38d38f3ce3ce3c038e34038e34d30e38d34c38e34d38e38d34e38d38d38d38d38d38e34e38d38d38d34038d38d38d38d34038d38d38f38e34034e34d30e38d34c34d34c34e34d30d34d34c34c34d34c34d30d34c38d38d34038d34c38d34c34034d34d34034d30d30d30c2cd34c30b34d34c34e34d30d34c34c34c34c34c30c2cc30b34c34c30d38d34c38d34c34034c34c34030c2c030d2cc2cd30b30b30c30b30d30c2cd34c34c34c34c34c30c2cc30b30b30b2c034c30b34c30b30d34c34c34030c2c030c2cb28c30b2ca30c2cb30c30b2cc30b30b30b30b30b30c2cc30b30b30b2c030b30b30b30b2c030b30b30d30c2c02cc2cb28c30b2ca2cb2ca2cc2cb28b2cb2ca2ca2cb2ca2cb28b2ca30b30b2c030b2ca30b2ca2c02cb2cb2c02cb28b28b28a24b2ca2892cb2ca2cc2cb28b2ca2ca2ca2ca2ca28a24a2892ca2ca28b30b2ca30b2ca2c02ca2ca2c028a24028b24a24b28928928a28928b28a24b2ca2ca2ca2ca2ca28a24a2892892892402ca2892ca28928b2ca2ca2c028a24028a24920a28924828a24928a28924a28928928928928928a24a28928928924028928928928924028928928b28a24024a24920a28924824924824a2492092492482482492482492092482892892402892482892482402492492402492092092081c924820724924824a2492092482482482482482081c82072482482092892482892482402482482402081c02091c81c92072072082072092081c92482482482482482081c82072072071c02482072482072092482482402081c02081c71882071c62081c72082071c82072072072072072081c82072072071c02072072072071c02072072092081c01c81c71882071c61c71c61c81c71871c71c61c61c71c61c71871c62072071c02071c62071c61c01c71c71c01c71871871861471c61851c71c61c81c71871c61c61c61c61c61861461851c61c61872071c62071c61c01c61c61c01861401871461471851851861851871861471c61c61c61c61c61861461851851851401c61851c61851871c61c61c01861401861451061851441861451861851461851851851851851861461851851851401851851851851401851851871861400061451061851441451441461451051451441441451441451051441851851401851441851441401451451401451050000000000000001451441461451051441441441441441040c41031441441051851441851441401441441401040c00000000000000000000000000000051441441441441441040c41031031030c01441031441031051441441401040c00000000000000000000000000000000000000000000001040c41031031030c01031031031030c01031031051040c00000000000000000000000000000000000000000000000000000001031030c01030c21030c20c00c30c30c00c30830000000000000000000000000000000000000000000000000000000000000031030c21030c20c00c20c20c00820400000000000000000000000000000000000000000000000000000000000000000000000000000030c20c20c0082040000000000000000000000000000000000000000000000000000000000000000000000000000000000000003082040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

private def unpack (bits width index : Nat) : Nat :=
  (bits >>> (width*index)) &&& ((1 <<< width)-1)

private def state (i : Nat) : Register :=
  let code := unpack stateData 9 i
  ⟨code%4,(code/4)%4,(code/16)%4,decide (code/64%2=1),decide (code/128%2=1),
    decide (code/256%2=1)⟩

private def jump (i : Nat) (start : Bool) (c : Nat) : Nat :=
  unpack jumpData 7 (8*i+(if start then 4 else 0)+c)

private def value (n i : Nat) : Nat := unpack valueData 6 (stateCount*n+i)

private def validJumps (start : Bool) : Bool :=
  (List.range stateCount).all fun i => (List.range 4).all fun c =>
    if (state i).Allowed c then
      decide (jump i start c<stateCount ∧ state (jump i start c)=(state i).advance c start)
    else true

private def validWeights (n : Nat) : Bool :=
  (List.range stateCount).all fun i => (List.range 4).all fun c =>
    let k := jump i (startAt n) c
    if k<stateCount ∧ 0<value n i then
      decide (value n i+weight c≤value (n+1) k)
    else true

private theorem stepsOK (start : Bool) : validJumps start=true := by
  cases start <;> decide +kernel

private theorem weights0 : validWeights 0=true := by decide +kernel
private theorem weights1 : validWeights 1=true := by decide +kernel
private theorem weights2 : validWeights 2=true := by decide +kernel
private theorem weights3 : validWeights 3=true := by decide +kernel
private theorem weights4 : validWeights 4=true := by decide +kernel
private theorem weights5 : validWeights 5=true := by decide +kernel
private theorem weights6 : validWeights 6=true := by decide +kernel
private theorem weights7 : validWeights 7=true := by decide +kernel
private theorem weights8 : validWeights 8=true := by decide +kernel
private theorem weights9 : validWeights 9=true := by decide +kernel
private theorem weights10 : validWeights 10=true := by decide +kernel
private theorem weights11 : validWeights 11=true := by decide +kernel
private theorem weights12 : validWeights 12=true := by decide +kernel
private theorem weights13 : validWeights 13=true := by decide +kernel
private theorem weights14 : validWeights 14=true := by decide +kernel
private theorem weights15 : validWeights 15=true := by decide +kernel
private theorem weights16 : validWeights 16=true := by decide +kernel
private theorem weights17 : validWeights 17=true := by decide +kernel
private theorem weights18 : validWeights 18=true := by decide +kernel
private theorem weights19 : validWeights 19=true := by decide +kernel
private theorem weights20 : validWeights 20=true := by decide +kernel
private theorem weights21 : validWeights 21=true := by decide +kernel
private theorem weights22 : validWeights 22=true := by decide +kernel
private theorem weights23 : validWeights 23=true := by decide +kernel
private theorem weights24 : validWeights 24=true := by decide +kernel
private theorem weights25 : validWeights 25=true := by decide +kernel
private theorem weights26 : validWeights 26=true := by decide +kernel
private theorem weights27 : validWeights 27=true := by decide +kernel
private theorem weights28 : validWeights 28=true := by decide +kernel
private theorem weights29 : validWeights 29=true := by decide +kernel
private theorem weights30 : validWeights 30=true := by decide +kernel
private theorem weights31 : validWeights 31=true := by decide +kernel
private theorem weights32 : validWeights 32=true := by decide +kernel
private theorem weights33 : validWeights 33=true := by decide +kernel
private theorem weights34 : validWeights 34=true := by decide +kernel
private theorem weights35 : validWeights 35=true := by decide +kernel
private theorem weights36 : validWeights 36=true := by decide +kernel


private theorem weightsOK (n : Nat) (below : n<37) : validWeights n=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 ∨ n=34 ∨ n=35 ∨ n=36 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact weights0
  · exact weights1
  · exact weights2
  · exact weights3
  · exact weights4
  · exact weights5
  · exact weights6
  · exact weights7
  · exact weights8
  · exact weights9
  · exact weights10
  · exact weights11
  · exact weights12
  · exact weights13
  · exact weights14
  · exact weights15
  · exact weights16
  · exact weights17
  · exact weights18
  · exact weights19
  · exact weights20
  · exact weights21
  · exact weights22
  · exact weights23
  · exact weights24
  · exact weights25
  · exact weights26
  · exact weights27
  · exact weights28
  · exact weights29
  · exact weights30
  · exact weights31
  · exact weights32
  · exact weights33
  · exact weights34
  · exact weights35
  · exact weights36

private theorem step_ok {i c : Nat} (iSmall : i<stateCount) (cSmall : c<4)
    (allowed : (state i).Allowed c) (start : Bool) :
    jump i start c<stateCount ∧ state (jump i start c)=(state i).advance c start := by
  have row := List.all_eq_true.mp (stepsOK start) i (List.mem_range.mpr iSmall)
  have cell := List.all_eq_true.mp row c (List.mem_range.mpr cSmall)
  simpa only [ite_eq_left allowed,decide_eq_true_eq] using cell

private theorem value_ok {n i c : Nat} (nSmall : n<37) (iSmall : i<stateCount)
    (cSmall : c<4) (kSmall : jump i (startAt n) c<stateCount) (positive : 0<value n i) :
    value n i+weight c≤value (n+1) (jump i (startAt n) c) := by
  have row := List.all_eq_true.mp (weightsOK n nSmall) i (List.mem_range.mpr iSmall)
  have cell := List.all_eq_true.mp row c (List.mem_range.mpr cSmall)
  simpa only [ite_eq_left (show jump i (startAt n) c<stateCount ∧ 0<value n i from ⟨kSmall,positive⟩),
    decide_eq_true_eq] using cell

private theorem final_weight :
    ∀ i : Fin stateCount,(state i.val).changed=true → value 37 i.val≤20 := by decide +kernel

private def previous (f : Nat→Nat) (n d : Nat) : Nat := if d≤n then f (n-d) else 0

private def ValidPrefix (f : Nat→Nat) (n : Nat) (r : Register) : Prop :=
  r.last=previous f n 1 ∧ r.before=previous f n 2 ∧ r.third=previous f n 3 ∧
  (r.ab=true ↔ ∃ i,i+1<n ∧ crossing (f i) (f (i+1))=true) ∧
  (r.ba=true ↔ ∃ i,i+1<n ∧ crossing (f (i+1)) (f i)=true) ∧
  (r.changed=true ↔ ∃ i,i<n ∧ f i≠expectedAt i)

private theorem heads (f : Nat→Nat) (n : Nat) :
    previous f (n+1) 1=f n ∧ previous f (n+1) 2=previous f n 1 ∧
      previous f (n+1) 3=previous f n 2 := by
  refine ⟨by simp [previous],?_,?_⟩
  · have eq : (n+1-2 : Nat)=n-1 := by omega
    simp only [previous,eq,show 2≤n+1 ↔ 1≤n by omega]
  · have eq : (n+1-3 : Nat)=n-2 := by omega
    simp only [previous,eq,show 3≤n+1 ↔ 2≤n by omega]

private theorem prefix_succ {f : Nat→Nat} {n : Nat} {r : Register} (good : ValidPrefix f n r) :
    ValidPrefix f (n+1) (r.advance (f n) (startAt n)) := by
  obtain ⟨last,before,third,ab,ba,changed⟩ := good
  obtain ⟨head,mid,tail⟩ := heads f n
  have recent (g : Nat→Nat→Bool) (zero : ∀ c,g 0 c=false)
      (used : Bool) (history : used=true ↔ ∃ i,i+1<n ∧ g (f i) (f (i+1))=true) :
      (used || g r.last (f n))=true ↔ ∃ i,i+1<n+1 ∧ g (f i) (f (i+1))=true := by
    rw [Bool.or_eq_true,history,last]
    constructor
    · rintro (⟨i,lt,yes⟩|new)
      · exact ⟨i,by omega,yes⟩
      by_cases positive : 1≤n
      · have endAt : n-1+1=n := by omega
        exact ⟨n-1,by omega,by simpa only [previous,ite_eq_left positive,endAt] using new⟩
      simp only [previous,ite_eq_right positive,zero,Bool.false_eq_true] at new
    rintro ⟨i,lt,yes⟩
    by_cases old : i+1<n
    · exact Or.inl ⟨i,old,yes⟩
    have whereAt : i=n-1 := by omega
    have endAt : i+1=n := by omega
    have previousAt : previous f n 1=f i := by
      rw [previous,ite_eq_left (show 1≤n by omega),←whereAt]
    exact Or.inr (by rwa [previousAt,←endAt])
  refine ⟨head.symm,last.trans mid.symm,before.trans tail.symm,?_,?_,?_⟩
  · exact recent crossing (by intro c;rfl) r.ab ab
  · have zero : ∀ c,crossing c 0=false := by intro c;simp [crossing,right]
    exact recent (fun a b=>crossing b a) zero r.ba ba
  change (r.changed || decide (f n≠expectedAt n)) = true ↔ _
  rw [Bool.or_eq_true,changed,decide_eq_true_eq]
  constructor
  · rintro (⟨i,below,wrong⟩|wrong)
    · exact ⟨i,by omega,wrong⟩
    exact ⟨n,by omega,wrong⟩
  rintro ⟨i,below,wrong⟩
  by_cases earlier : i<n
  · exact Or.inl ⟨i,earlier,wrong⟩
  exact Or.inr (by rwa [show i=n by omega] at wrong)

theorem locked (a b : Nat→Bool)
    (adjacent : ∀ i,i+1<37 → ¬(a i=true ∧ a (i+1)=true) ∧ ¬(b i=true ∧ b (i+1)=true))
    (crossed : ∀ i j,i+2≤j → j≤i+3 → j<37 →
      ¬(a i=true ∧ b j=true) ∧ ¬(b i=true ∧ a j=true))
    (direction : ∀ i j,i<j → j+1<37 →
      ¬(a i=true ∧ b (i+1)=true ∧ a j=true ∧ b (j+1)=true) ∧
      ¬(b i=true ∧ a (i+1)=true ∧ b j=true ∧ a (j+1)=true))
    (dense : 20≤∑ i ∈ Finset.range 37,((if a i then 1 else 0)+(if b i then 1 else 0))) :
    ∀ i,i<37 → a i=decide (i%4=0) ∧ b i=decide (i%4=0) := by
  let f (i : Nat) := mask (a i) (b i)
  have cSmall (i : Nat) : f i<4 := by dsimp [f,mask]; split <;> split <;> decide
  have leftf (i : Nat) : left (f i)=a i := left_mask _ _
  have rightf (i : Nat) : right (f i)=b i := right_mask _ _
  have past (n : Nat) (small : n<37) (r : Register) (good : ValidPrefix f n r) :
      r.Allowed (f n) := by
    obtain ⟨last,before,third,ab,ba,changed⟩ := good
    have previous_left (d : Nat) (hit : left (previous f n d)=true) :
        d≤n ∧ a (n-d)=true := by
      by_cases placed : d≤n
      · exact ⟨placed,by simpa only [previous,ite_eq_left placed,leftf] using hit⟩
      simp only [previous,ite_eq_right placed,show left 0=false by decide,Bool.false_eq_true] at hit
    have previous_right (d : Nat) (hit : right (previous f n d)=true) :
        d≤n ∧ b (n-d)=true := by
      by_cases placed : d≤n
      · exact ⟨placed,by simpa only [previous,ite_eq_left placed,rightf] using hit⟩
      simp only [previous,ite_eq_right placed,show right 0=false by decide,Bool.false_eq_true] at hit
    refine ⟨cSmall n,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_left 1 (last ▸ first)
      have step : n-1+1=n := by omega
      exact (adjacent (n-1) (by omega)).1 ⟨yes,by rw [step]; rwa [leftf] at second⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_right 1 (last ▸ first)
      have step : n-1+1=n := by omega
      exact (adjacent (n-1) (by omega)).2 ⟨yes,by rw [step]; rwa [rightf] at second⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_left 2 (before ▸ first)
      exact (crossed (n-2) n (by omega) (by omega) small).1 ⟨yes,by rwa [rightf] at second⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_right 2 (before ▸ first)
      exact (crossed (n-2) n (by omega) (by omega) small).2 ⟨yes,by rwa [leftf] at second⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_left 3 (third ▸ first)
      exact (crossed (n-3) n (by omega) (by omega) small).1 ⟨yes,by rwa [rightf] at second⟩
    · intro ⟨first,second⟩
      obtain ⟨placed,yes⟩ := previous_right 3 (third ▸ first)
      exact (crossed (n-3) n (by omega) (by omega) small).2 ⟨yes,by rwa [leftf] at second⟩
    · intro ⟨already,new⟩
      obtain ⟨i,endAt,used⟩ := ab.mp already
      obtain ⟨iLeft,iRight⟩ := Bool.and_eq_true_iff.mp used
      obtain ⟨nowL,nowR⟩ := Bool.and_eq_true_iff.mp new
      obtain ⟨placed,yes⟩ := previous_left 1 (last ▸ nowL)
      have step : n-1+1=n := by omega
      exact (direction i (n-1) (by omega) (by omega)).1
        ⟨by rwa [leftf] at iLeft,by rwa [rightf] at iRight,yes,by rw [step]; rwa [rightf] at nowR⟩
    intro ⟨already,new⟩
    obtain ⟨i,endAt,used⟩ := ba.mp already
    obtain ⟨iLeft,iRight⟩ := Bool.and_eq_true_iff.mp used
    obtain ⟨nowL,nowR⟩ := Bool.and_eq_true_iff.mp new
    obtain ⟨placed,yes⟩ := previous_right 1 (last ▸ nowR)
    have step : n-1+1=n := by omega
    exact (direction i (n-1) (by omega) (by omega)).2
      ⟨by rwa [rightf] at iRight,by rwa [leftf] at iLeft,yes,by rw [step]; rwa [leftf] at nowL⟩
  have evolves (n : Nat) (small : n≤37) :
      ∃ i<stateCount,ValidPrefix f n (state i) ∧
        (∑ j ∈ Finset.range n,weight (f j))+1≤value n i := by
    induction n with
    | zero =>
      refine ⟨0,by decide,?_,by simp [show value 0 0=1 by decide]⟩
      change ValidPrefix f 0 ⟨0,0,0,false,false,false⟩
      simp [ValidPrefix,previous]
    | succ n ih =>
      obtain ⟨i,iSmall,good,paid⟩ := ih (by omega)
      have allowed := past n (by omega) (state i) good
      obtain ⟨within,next⟩ := step_ok iSmall (cSmall n) allowed (startAt n)
      refine ⟨jump i (startAt n) (f n),within,next.symm ▸ prefix_succ good,?_⟩
      have amount := value_ok (by omega : n<37) iSmall (cSmall n) within (by omega)
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨i,within,good,paid⟩ := evolves 37 (by decide)
  have many : 20≤∑ j ∈ Finset.range 37,weight (f j) := by simpa only [f,weight_mask] using dense
  have same (j : Nat) (valid : j<37) : f j=expectedAt j := by
    by_contra wrong
    have changed := good.2.2.2.2.2.mpr ⟨j,valid,wrong⟩
    have few := final_weight ⟨i,within⟩ changed
    change value 37 i≤20 at few
    omega
  intro j within
  have eq := same j within
  have lhs := congrArg left eq
  have rhs := congrArg right eq
  rw [leftf] at lhs
  rw [rightf] at rhs
  by_cases start : j%4=0
  · simpa [expectedAt,expected,startAt,start,left,right] using And.intro lhs rhs
  simpa [expectedAt,expected,startAt,start,left,right] using And.intro lhs rhs

#print axioms locked
end Erdos556External.C39P36ContactTable
