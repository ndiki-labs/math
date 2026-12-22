module
import all Odd32FanBlockTable

namespace Erdos556External.C28LongContactCounts
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private structure Window where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  fifth : Nat
  deriving DecidableEq

private def Window.shift (w : Window) (c : Nat) : Window :=
  ⟨c,w.first,w.second,w.third,w.fourth⟩

private def compatible (a b : Nat) : Prop := a=0 ∨ b=0 ∨ a≤1 ∧ b≤1

private def Window.Allowed (w : Window) (c : Nat) : Prop :=
  c≤4 ∧ c+w.first≤4 ∧ compatible c w.second ∧ compatible c w.third ∧
  compatible c w.fourth ∧ compatible c w.fifth ∧
  ¬(0<c ∧ 0<w.first ∧ 0<w.second ∧ 0<w.third)

private instance (w : Window) (c : Nat) : Decidable (w.Allowed c) := by
  unfold Window.Allowed compatible
  infer_instance


private def winData : Nat := 0x400800300c00700202901002400b29001f2f408327700630809728b01a2ef07e27200101402800f03c02300a0cd0500b403709b28f01e2f30822760050640c804b12c0af03240119038411330709628a0191f43e81775dc36b0fa7d055f2ee07d9c47534e2271000
private def jumpData : Nat := 0x23468d196c68d19fac8d1a33e571a3468caa3468cf54c68d09e288d1a3464f1a3468c9a3468d192c68d1a3248d1a346471a3468c8e3468ced1468d19da28d1a33a431a34674863468ce50468d19ca08d1a3383f1a346707e3468cdcf468d19b9e8d1a3363b1a2416c763468d18e468d1a31b8d1a346351a3468c663468d18c468d1a3178d1a3462d1a3468c563468d18a468d1a3138d1a335251a34668463468cd08c68d199908d1a333211a346643e3468cc87c68d1a30e8d1a3461b1a3468c323468d185c68d1a30a8d1a346131a3468c223468d184468d1a3078d1a3460f1a346621a3468cc43468d198058d1a3300b1a3468c123468d181c68d1a3038d1a346051a3468c0a3468d181468d1a3018d1a346031a3465e063468cbc0c68d1a3008d1a346011a3468c023468cb80458701700
private def scoreData : Nat := 0x2949d272a5273a4e939ca739ca7294a939ce52a4e729ce5394a339ca728d27394a528ce7294a3394a3294651a4e7394a939ca729ca519ca51946319ce53946939ca528ca3184e7294a3394a328c6129463184a31846308c27394e51a4e7294a528c6528c6318427394a519ca51946318c2129463184a318463084630841f184210842109ce5294672946518c6318c6308421094a318c2518c2318421084630841f1841f0841f083e0f741ef7c1ee7be528c630946308c2308421083e0f7c2318420f8c20f841f07bdf083e0f73e0e7bdef741cf735cf73dce739ef8c61083e3083e0f83def83dee7b9cf841f07b9f073def73dce741cf735cf739af739ae735cd63dce6b9ce7ba107c1ee7c1cf7bdef739ef739ce6ba0e7b9ae7b9cd7b9ce735ae735cd63dce6b9cd6b9cd7358f735ae735cd839ee6b9ee735ee739cd739cd6b5ad739ae6b1ee735ce6b5ad639cd7358f739ad6b58e735ad639ac635ac6b1ce6b9ac7b9cd735cd6b1ad6b1ac62dce6b9ac7b9cd6b58d6316e735ad639ad6318c5b5ac6316d6316c6318c739ae6b1ee735ad6b18c6b18c62d6b739ad6b1cd6b18c6316b5b5ac6316d6316c5ad6c62d8b5316b5316a529ce6b5ac735ac6318c5b18c5ad6b52dad6318b6b18b62d6b5a96c62d8b52d8a5ad6a5314b4a54a4a9494a54a6b58c62dac62d8b5ad6b5ad6a5294b6316c5a96c52d6b5294a5314b4a54a4a50a529294a1283a9294a5295298c5b16a5b14b5a96a5294a525494a98a5a52a525285292a4a5294a1283a92942529425284a0ea4a5094a549629694a9494a14952528525284a1094a50941d494a129425083a5284a0ea4a509420e94a1283a9283a5284a12942507525284a529421294210839d2942507525284a10841ce94a1283a929421073a528420e941ce8421084a50941d494a128421074210739ce64a50941d494a10839ce732528420e9420e739cc841d07320e6320e63152942507525284210739ce739ce631929421074a10739ce7318c841d0731905398c6320a7210c5218a4210a54a50841d2841ce7398c7398c6314a6420e8398c829cc6318a5320a7210c521066294a420c831148521084295083a0e6320a7318c6298c6294a5219053908629083314a5290a420c8311484194a42108320c4521084210a5414e4218a420cc5294a4294a42108521064188a420ca5210841908320c45210642106420c831148319084290841906229083290a420c8420c831888419062290832106418c4420c831148418c631108320c4520c442108421064188a420c8320c6220c621884121064188a420c6310c420908320c45210631082420c83110620906208084190622908318c631086310842084841906229083188421042420c8311083188410906310841084200000021064188a420c63108421084208421210641888418c42104210906310841084210842000000000000000000084190622106310842108210842108483188420842108421084200000000000000000000000000000000000020c6210821084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def unpack (bits width index : Nat) : Nat := (bits >>> (width*index)) &&& ((1 <<< width)-1)

private def win (i : Nat) : Window :=
  let code := unpack winData 12 i
  ⟨code%5,(code/5)%5,(code/25)%5,(code/125)%5,(code/625)%5⟩

private def step (i c : Nat) : Nat := unpack jumpData 7 (5*i+c)
private def score (n i : Nat) : Nat := unpack scoreData 5 (70*n+i)

private def validSteps : Bool :=
  (List.range 70).all fun i=>(List.range 5).all fun c=>
    if (win i).Allowed c then decide (step i c<70 ∧ win (step i c)=(win i).shift c)
    else true

private def validWeights (n : Nat) : Bool :=
  (List.range 70).all fun i=>(List.range 5).all fun c=>
    if step i c<70 then decide (score n i+c≤score (n+1) (step i c)) else true

private theorem stepsOK : validSteps=true := by decide +kernel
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


private theorem weightsOK (n : Fin 26) : validWeights n.val=true := by
  have low : n.val<26 := n.isLt
  generalize h : n.val=m at *
  have cells : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 := by omega
  rcases cells with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private theorem limitOK (i : Fin 70) : score 26 i.val≤20 := by
  have all : ∀ v : Fin 70,score 26 v.val≤20 := by decide +kernel
  exact all i

private theorem step_ok {i c : Nat} (iSmall : i<70) (cSmall : c<5) (allowed : (win i).Allowed c) :
    step i c<70 ∧ win (step i c)=(win i).shift c := by
  have all := List.all_eq_true.mp stepsOK i (List.mem_range.mpr iSmall)
  have atColumn := List.all_eq_true.mp all c (List.mem_range.mpr cSmall)
  simpa only [ite_eq_left allowed,decide_eq_true_eq] using atColumn

private theorem score_ok {n i c : Nat} (nSmall : n<26) (iSmall : i<70) (cSmall : c<5)
    (stepSmall : step i c<70) : score n i+c≤score (n+1) (step i c) := by
  have all := List.all_eq_true.mp (weightsOK ⟨n,nSmall⟩) i (List.mem_range.mpr iSmall)
  have atColumn := List.all_eq_true.mp all c (List.mem_range.mpr cSmall)
  simpa only [ite_eq_left stepSmall,decide_eq_true_eq] using atColumn

private def previous (f : Nat → Nat) (n gap : Nat) : Nat :=
  if gap≤n then f (n-gap) else 0

private def trailing (f : Nat → Nat) (n : Nat) : Window :=
  ⟨previous f n 1,previous f n 2,previous f n 3,previous f n 4,previous f n 5⟩

private theorem next_trailing (f : Nat → Nat) (n : Nat) :
    trailing f (n+1)=(trailing f n).shift (f n) := by
  have first : previous f (n+1) 1=f n := by simp [previous]
  have later (k : Nat) : previous f (n+1) (k+1)=previous f n k := by
    by_cases h : k≤n
    · have yes : k+1≤n+1 := by omega
      simp [previous, h, yes, show n+1-(k+1)=n-k by omega]
    have no : ¬(k+1≤n+1) := by omega
    simp [previous,h,no]
  simp only [trailing,Window.shift,first,later]

/-- A 26-column table for the four simultaneous attachment rows. -/
theorem bound (f : Nat → Nat) (n : Nat) (fit : n≤26)
    (atMost : ∀ (k : Nat), f k≤4) (adjacent : ∀ (k : Nat), f k+f (k+1)≤4)
    (distant : ∀ (i j : Nat), (i + 2 ≤ j) → (j ≤ i + 5) → (0 < f i) → (0 < f j) → f i ≤ 1 ∧ f j ≤ 1)
    (noRun : ∀ (i : Nat), ¬(0<f i ∧ 0<f (i+1) ∧ 0<f (i+2) ∧ 0<f (i+3))) :
    ∑ k ∈ Finset.range n,f k≤20 := by
  have permitted (t : Nat) : (trailing f t).Allowed (f t) := by
    have adj : f t+previous f t 1≤4 := by
      unfold previous
      split_ifs with h
      · have cap := adjacent (t-1)
        rwa [show t-1+1=t by omega,Nat.add_comm] at cap
      simpa only [Nat.add_zero] using atMost t
    have far (gap : Nat) (lo : 2≤gap) (hi : gap≤5) :
        compatible (f t) (previous f t gap) := by
      unfold previous compatible
      split_ifs with h
      · by_cases here : f t=0
        · exact Or.inl here
        by_cases there : f (t-gap)=0
        · exact Or.inr (Or.inl there)
        have paid := distant (t-gap) t (by omega) (by omega) (by omega) (by omega)
        exact Or.inr (Or.inr ⟨paid.2,paid.1⟩)
      exact Or.inr (Or.inl rfl)
    have run : ¬(0<f t ∧ 0<previous f t 1 ∧ 0<previous f t 2 ∧ 0<previous f t 3) := by
      intro ⟨curr,one,two,three⟩
      have t3 : 3≤t := by
        by_contra! h
        simpa only [previous,if_neg (by omega : ¬3≤t),Nat.lt_irrefl] using three
      have h1 : 1≤t := by omega
      have h2 : 2≤t := by omega
      simp only [previous,if_pos h1,if_pos h2,if_pos t3] at one two three
      exact noRun (t-3) ⟨three,(by rwa [show t-3+1=t-2 by omega]),
        (by rwa [show t-3+2=t-1 by omega]),(by rwa [show t-3+3=t by omega])⟩
    exact ⟨atMost t,adj,far 2 (by decide) (by decide),far 3 (by decide) (by decide),
      far 4 (by decide) (by decide),far 5 (by decide) (by decide),run⟩
  have evolves (k : Nat) (small : k≤26) :
      ∃ i<70,win i=trailing f k ∧ (∑ j ∈ Finset.range k,f j)≤score k i := by
    induction k with
    | zero => exact ⟨0,by decide,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨i,iSmall,old,credited⟩ := ih (by omega)
      have cSmall : f k<5 := by have := atMost k;omega
      have allowed : (win i).Allowed (f k) := old.symm ▸ permitted k
      obtain ⟨valid,new⟩ := step_ok iSmall cSmall allowed
      refine ⟨step i (f k),valid,?_ ,?_⟩
      · rw [new,old,next_trailing]
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add_right credited _).trans (score_ok (by omega) iSmall cSmall valid)
  obtain ⟨i,iSmall,_,final⟩ := evolves 26 (by decide)
  have related : Finset.range n ⊆ Finset.range 26 := Finset.range_mono fit
  exact (Finset.sum_le_sum_of_subset_of_nonneg related (fun _ _ _=>Nat.zero_le _)).trans
    (final.trans (limitOK ⟨i,iSmall⟩))

#print axioms bound
end Erdos556External.C28LongContactCounts
