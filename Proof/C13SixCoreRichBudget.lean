module
import all C13SixCoreGroups
import all C13SixReturnCredit

/-! Christian Hissibini, private. Account for the dense marked pieces
and all components of the actual peeled cut in the same budget. -/
namespace Erdos556External.C13SixCoreRichBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13CliqueSevenBipartiteCore
open C13SixThirtyFastArithmetic (fastCap)
open C13PartitionEdgeLedger (directed)
open C13CliqueTenRowLedger (row)
open C13SixReturnCredit (credit at_least)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem four {n : Nat} {G : Graph n} {H L : Finset (Fin n)} {a : Fin n}
    (Q : CompleteComponent G H L a) (apart : Disjoint H L) :
    ∃ b∈H,Nonempty (On (relation G) 4 a b (↑(H∪L) : Set (Fin n))) := by
  classical
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin n)).card<Q.left.card by rw [Q.left_size,Finset.card_singleton];decide)
  have ba : b≠a := by simpa using hba
  obtain ⟨c,hc,hcba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin n)).card<Q.left.card by rw [Q.left_size];simp [ba.symm])
  have ca : c≠a := fun e=>hcba (by simp [e])
  have cb : c≠b := fun e=>hcba (by simp [e])
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<Q.right.card by have := Q.right_size;omega)
  obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset (Fin n)).card<Q.right.card by have := Q.right_size;simp;omega)
  have yx : y≠x := by simpa using hyx
  have cross {u v : Fin n} (uQ : u∈Q.left) (vQ : v∈Q.right) : u≠v :=
    fun eq=>Finset.disjoint_left.mp apart (Q.left_sub uQ) (eq.symm ▸ Q.right_sub vQ)
  have edge {u v : Fin n} (uQ : u∈Q.left) (vQ : v∈Q.right) : G.adj u v=true :=
    (Finset.mem_filter.mp (Q.left_rows u uQ ▸ vQ : v∈row G L u)).2
  let path : Fin 5→Fin n := ![a,x,b,y,c]
  have simple : Function.Injective path := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [path,ba,ba.symm,ca,ca.symm,cb,cb.symm,yx,yx.symm,cross Q.anchor hx,(cross Q.anchor hx).symm,
        cross Q.anchor hy,(cross Q.anchor hy).symm,cross hb hx,(cross hb hx).symm,
        cross hb hy,(cross hb hy).symm,cross hc hx,(cross hc hx).symm,cross hc hy,(cross hc hy).symm] at eq ⊢
  refine ⟨c,Q.left_sub hc,⟨⟨⟨path,simple,rfl,rfl,?_⟩,?_⟩⟩⟩
  · intro i
    fin_cases i
    · exact edge Q.anchor hx
    · exact (G.symm _ _).trans (edge hb hx)
    · exact edge hb hy
    exact (G.symm _ _).trans (edge hc hy)
  intro i
  have aH := Q.left_sub Q.anchor
  have bH := Q.left_sub hb
  have cH := Q.left_sub hc
  have xL := Q.right_sub hx
  have yL := Q.right_sub hy
  fin_cases i <;> simp [path,aH,bH,cH,xL,yL]

def cutCap (width rich components active : Nat) : Nat :=
  let v := width-6*rich
  if components=0 then 2*v-(if 4≤v then 4 else 0) else 2*v+active-6*components

def lightCap (width components active : Nat) : Nat :=
  if components=0 then fastCap width else
    min (fastCap (width-active)+components*(width-active)+(components*active+3*components)/2)
      (fastCap (width-3)+width)

structure Budget {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n} (M : Shortest G f 6)
    (W H L : Finset (Fin n)) where
  rich : Nat
  components : Nat
  active : Nat
  markedFit : 6*rich+3*components≤H.card
  activeFit : 3*components≤active ∧ active≤L.card
  coreEmpty : components=0 ↔ active=0
  markedEdges : G.edgeCountIn H.toList≤2*H.card+3*rich
  lightEdges : G.edgeCountIn L.toList≤lightCap L.card components active
  cut : directed G H L≤cutCap W.card rich components active
  cutLower : 3*active≤directed G H L
  markedCredit : 18*rich+3*components≤credit M H
  lightCredit : 3*active≤credit M L

private theorem capTable : ∀ l : Fin 32,∀ a : Fin 32,3≤a.val→a.val≤l.val→
    C13CliqueSixCoreLight.lightCap l.val a.val≤fastCap (l.val-3)+l.val := by decide +kernel

theorem pack {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n} (M : Shortest G f 6) (long : 11≤M.length)
    (brief : M.length≤12) (W : Finset (Fin n)) (size : W.card≤31)
    (avoid : ¬G.ContainsCycle 13) (out : ∀ x∈W,x∉Set.range f)
    (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    let H := marked G f W
    let L := W\H
    Nonempty (Budget M W H L) := by
  classical
  intro H L
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ h g=>(Finset.mem_sdiff.mp g).2 h)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have shape := Finset.card_union_of_disjoint apart
  rw [cover] at shape
  have lRoom := (Finset.card_le_card lW).trans size
  have free : Free G H L := by
    intro x hx y hy
    rw [cover]
    exact no_six M long out hx hy
  obtain ⟨D,_⟩ := C13SixMarkedComponents.paid M long W out off
  have richFit : 6*D.count≤H.card := D.size ▸ Finset.card_le_card D.sub
  have rW := D.sub.trans hW
  have quietR (x : Fin n) (hx : x∈D.rich) : (slots M x).card=0 := by
    obtain ⟨S,sR,six,many,hS⟩ := D.witness x hx
    obtain ⟨y,hy,⟨P⟩⟩ := C13SixTwelveRim.start G S six many hS
    rw [(markedMissing%) M long out off (D.sub hx)
      ⟨y,D.sub (sR hy),⟨⟨P.path,fun j=>rW (sR (P.contained j))⟩⟩⟩,Finset.card_empty]
  have payR : 18*D.count≤credit M D.rich := by
    have bill := at_least M (Finset.Subset.refl D.rich) (fun x hx=>(quietR x hx).le)
    rw [D.size] at bill
    omega
  rcases C13SixRichCut.peel apart free D with small|⟨C,alive,cross⟩
  · have normal := C13CliqueSixRemainder.paid G L lRoom avoid
    have fast := C13SixThirtyFastArithmetic.fastCap_exact ⟨L.card,by omega⟩
    change C13CliqueSixRemainder.cap L.card=fastCap L.card at fast
    rw [fast] at normal
    refine ⟨⟨D.count,0,0,by omega,by simp,by simp,D.edges,by simpa [lightCap] using normal,
      ?_,by simp,by simpa using payR.trans (C13SixReturnCredit.mono M D.sub),by simp⟩⟩
    simpa only [cutCap,ite_true,shape] using small
  have xSub : C.left⊆H := C.left_sub.trans Finset.sdiff_subset
  have ySub : C.right⊆L := C.right_sub
  have sep := apart.mono xSub ySub
  have subFree := free_mono free xSub ySub
  obtain ⟨c,count,fit,edges,whole,atRight⟩ := C13SixCoreGroups.paid apart free xSub ySub
    C.liveLeft C.liveRight avoid lRoom
  obtain ⟨x,hx⟩ := alive
  have cPos : 0<c := by have := Finset.card_pos.mpr (show C.left.Nonempty from ⟨x,hx⟩);omega
  obtain ⟨Q⟩ := component G C.left C.right sep subFree C.liveLeft C.liveRight x hx
  have aFit : Q.right.card≤L.card := Finset.card_le_card (Q.right_sub.trans ySub)
  have light := C13CliqueSixCoreLight.paid Q apart xSub ySub free lRoom avoid
  have light₂ := light.trans (capTable ⟨L.card,by omega⟩ ⟨Q.right.card,by omega⟩ Q.right_size aFit)
  have together : D.rich∪C.left⊆H := Finset.union_subset D.sub xSub
  have apartRich : Disjoint D.rich C.left :=
    Finset.disjoint_left.mpr (fun _ hD hC=>(Finset.mem_sdiff.mp (C.left_sub hC)).2 hD)
  have markFit := Finset.card_le_card together
  rw [Finset.card_union_of_disjoint apartRich,D.size,count] at markFit
  have aSize := Finset.card_le_card ySub
  have baseCut : directed G C.left C.right≤directed G H L := by
    unfold directed
    exact (Finset.sum_le_sum (s:=C.left)
      (fun x (_ : x∈C.left)=>Finset.sum_le_sum_of_subset_of_nonneg ySub (fun _ _ _=>Nat.zero_le _))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg xSub (fun _ _ _=>Nat.zero_le _))
  have quietA (y : Fin n) (hy : y∈C.right) : (slots M y).card=0 := by
    obtain ⟨a,P,hyP⟩ := atRight y hy
    rw [(activeFromComponent%) M long (by omega) out off xSub ySub P hyP,Finset.card_empty]
  have quietM (x : Fin n) (hx : x∈C.left) : (slots M x).card≤2 := by
    obtain ⟨P⟩ := component G C.left C.right sep subFree C.liveLeft C.liveRight x hx
    obtain ⟨y,hy,⟨path⟩⟩ := four P sep
    let route : On (relation G) 4 x y (↑W : Set (Fin n)) := ⟨path.path,fun i=>
      (Finset.union_subset (xSub.trans hW) (ySub.trans lW)) (path.contained i)⟩
    exact (C13SixChordRowLimits.paid M long brief out off (4 : Fin 5) (xSub hy) route).1
  have payX : 3*c≤credit M C.left := by
    have bill := at_least M (Finset.Subset.refl C.left) quietM
    rw [count] at bill
    omega
  have payY : 3*C.right.card≤credit M L := by
    have bill := at_least M ySub (fun y hy=>(quietA y hy).le)
    omega
  have payH : 18*D.count+3*c≤credit M H := by
    have add := Nat.add_le_add payR payX
    have loose := C13SixReturnCredit.mono M together
    unfold credit at loose add
    rw [Finset.sum_union apartRich] at loose
    exact add.trans loose
  refine ⟨⟨D.count,c,C.right.card,markFit,⟨fit,aSize⟩,by omega,D.edges,?_,?_,by omega,payH,payY⟩⟩
  · unfold lightCap
    simp only [ite_eq_right (by omega : c≠0)]
    exact le_min whole light₂
  unfold cutCap
  simp only [ite_eq_right (by omega : c≠0)]
  rw [shape]
  omega

#print axioms pack
end Erdos556External.C13SixCoreRichBudget

