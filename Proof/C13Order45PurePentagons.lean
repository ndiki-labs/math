module
public meta import Lean.PrivateName
import all C13Order45PureNumbers
import all C13Order45TenShore
import all C13Order44PurePentagons

/-! Christian Hissibini, private. Exclude three or more pure pentagons
in an actual shortest-rim deletion chain on an order-45 block. -/
namespace Erdos556External.C13Order45PurePentagons

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13TerminalSafe (Independent)
open C13BipartiteDefects (side sideList size_sum oriented independent defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13PurePentagonBudget (Paths)
open C13WidePentagonBudget (widePack)
open C13Order44PureNumbers (low gain sidesDebt)
open C13Order45PureNumbers
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "wideRetention%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order44PurePentagons name.getId))

private abbrev floor (s : Nat) := (wideRetention% Erdos556External.C13Order44PurePentagons.floor) s

private theorem select_shore {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool) (c : Bool) (d : Nat)
    (small : 4≤(side part (!c)).card) (spend : (∑ x∈side part c,(defects H part c x).card)≤d) :
    ∃ W : Finset (Fin m),W⊆side part c ∧ Paths H W ∧
      W.card-1=saving (side part c).card (side part (!c)).card
        (weak H part c (floor (side part (!c)).card)).card d := by
  classical
  let a := (side part c).card
  let b := (side part (!c)).card
  let p := (weak H part c (floor b)).card
  let A := retained H part c (floor b)
  let Z := if 5≤A.card then A else ∅
  have count : A.card=a-p := retained_card H part c (floor b)
  obtain ⟨sub,equal,paths⟩ :=
    (wideRetention% Erdos556External.C13Order44PurePentagons.retained_paths) H part c small
  change Z⊆side part c at sub
  change Z.card-1=gain A.card at equal
  change Paths H Z at paths
  change ∃ W : Finset (Fin m),W⊆side part c ∧ Paths H W ∧ W.card-1=saving a b p d
  by_cases five : FiveAvailable a b d
  · by_cases better : gain (a-p)≤4
    · obtain ⟨W,contains,rows,Wpaths⟩ :=
        C13FiveLeastDeficient.paths H part c d five.1 spend five.2.1 five.2.2
      exact ⟨W,contains,Wpaths,by rw [rows,saving,ite_eq_left five,Nat.max_eq_right better]⟩
    exact ⟨Z,sub,paths,by rw [equal,count,saving,ite_eq_left five,Nat.max_eq_left (by omega : 4≤gain (a-p))]⟩
  exact ⟨Z,sub,paths,by rw [equal,count,saving,ite_eq_right five,Nat.max_zero]⟩

theorem excludes {m t : Nat} (G : Graph 45) (label : Fin m ↪ Fin 45)
    (chain : C13TerminalChain.Chain G m label (List.replicate t 5))
    (lower : 3≤t) (shorter : MissingShorterOdd G 5) (dense : 382≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (endBipartite : (relation (G.induced label label.injective)).Bipartite) : False := by
  classical
  obtain ⟨part,proper⟩ := endBipartite
  let H := relation (G.induced label label.injective)
  have parts (c : Bool) : Independent (G.induced label label.injective) (side part c) :=
    independent H part proper c
  have cap (c : Bool) : (side part c).card≤20 := by
    have count := stable ((side part c).map label) (by
      intro x hx y hy edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact parts c i hi j hj edge)
    simpa using count
  obtain ⟨c,order⟩ : ∃ c : Bool,(side part c).card≤(side part (!c)).card := by
    by_cases h : (side part false).card≤(side part true).card
    · exact ⟨false,h⟩
    exact ⟨true,by simpa using Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
  let a := (side part c).card
  let b := (side part (!c)).card
  have sizes : a+b=m := size_sum part c
  have mass := C13TerminalCharges.Chain.size chain
  simp only [List.sum_replicate,Nat.nsmul_eq_mul] at mass
  have upper : t≤9 := by omega
  have total : a+b=45-5*t := by omega
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have plain := C13WidePentagonBudget.accounts G label chain shorter avoid (2*m)
    (fun r clean=>C13PentagonTerminalContacts.coarse G r label shorter clean)
  rw [hEdges] at plain
  have orient := oriented H part proper c
  change H.edgeCount+(∑ x∈side part c,(defects H part c x).card)=a*b at orient
  have need : 382≤a*b+widePack t+2*(a+b)*t := by
    rw [sizes,Nat.mul_comm (2*m)]
    omega
  have smallA := lower_opposite t a b lower upper total order (cap (!c)) need
  have smallB : 4≤b := smallA.trans order
  let p := (weak H part c (floor b)).card
  let q := (weak H part (!c) (floor a)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have fA : floor b≤b := Nat.sub_le _ _
  have fB : floor a≤a := Nat.sub_le _ _
  have paid := bills H part proper c (floor b) (floor a) fA (by exact fB)
  change max (max (p*(b-floor b+1)) (q*(a-floor a+1)))
    (p*(b-floor b+1)+q*(a-floor a+1)-p*q)≤a*b-H.edgeCount at paid
  have threshold (s : Nat) : s-floor s+1=low s := by
    change s-(s-(s-4)/2)+1=(s-4)/2+1
    omega
  rw [threshold,threshold] at paid
  change sidesDebt a b p q≤a*b-H.edgeCount at paid
  let d := a*b-H.edgeCount
  have fitD : d≤a*b := Nat.sub_le _ _
  have edges : H.edgeCount=a*b-d := by dsimp [d];omega
  have rowsA : (∑ x∈side part c,(defects H part c x).card)≤d := by omega
  have rowsB : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by
    have h := oriented H part proper (!c)
    rw [Bool.not_not] at h
    change H.edgeCount+_=b*a at h
    rw [Nat.mul_comm b a] at h
    omega
  obtain ⟨U,uSub,uPaths,uGain⟩ := select_shore H part c d smallB rowsA
  obtain ⟨V,vSub,vPaths,vGain⟩ := select_shore H part (!c) d (by simpa only [Bool.not_not] using smallA) rowsB
  change U.card-1=saving a b p d at uGain
  have gainV : V.card-1=saving b a q d := by simpa only [Bool.not_not] using vGain
  have disjoint (X Y : Finset (Fin m)) (xs : X⊆side part c) (ys : Y⊆side part (!c)) :
      Disjoint X Y := Finset.disjoint_left.mpr (by
    intro i hx hy
    have xSide := (C13BipartiteDefects.member part c i).mp (xs hx)
    have ySide := (C13BipartiteDefects.member part (!c) i).mp (ys hy)
    have bad := xSide.symm.trans ySide
    cases c <;> cases bad)
  have refined := C13WidePentagonBudget.accounts G label chain shorter avoid
    (2*m-(U.card-1)-(V.card-1)) (fun r clean=>
      C13PurePentagonBudget.cut G r label shorter avoid clean U V (disjoint U V uSub vSub) uPaths vPaths)
  rw [hEdges,edges,uGain,gainV] at refined
  have numerical : t*(2*m-saving a b p d-saving b a q d)=
      t*(2*(a+b)-saving a b p d-saving b a q d) := congrArg
    (fun n=>t*(2*n-saving a b p d-saving b a q d)) sizes.symm
  rw [numerical] at refined
  obtain ⟨ht,ha,hb,hp,hq,dCap⟩ := boundary t a b p q d lower upper total order (cap (!c))
    pFit qFit paid fitD (dense.trans refined)
  have fa : floor a=7 := by rw [ha];decide
  have fb : floor b=7 := by rw [hb];decide
  have pSix : (weak H part c 7).card=6 := by
    change (weak H part c (floor b)).card=6 at hp
    rwa [fb] at hp
  have qSix : (weak H part (!c) 7).card=6 := by
    change (weak H part (!c) (floor a)).card=6 at hq
    rwa [fa] at hq
  obtain ⟨X,xSub,xSize,xPaths⟩ := C13Order45TenShore.paths H part c ha hb pSix (rowsA.trans dCap)
  obtain ⟨Y,ySub,ySize,yPaths⟩ := C13Order45TenShore.paths H part (!c)
    hb (by simpa only [Bool.not_not] using ha) qSix (rowsB.trans dCap)
  have exactM : m=20 := by omega
  have cap2 := C13WidePentagonBudget.accounts G label chain shorter avoid
    (2*m-(X.card-1)-(Y.card-1)) (fun r clean=>
      C13PurePentagonBudget.cut G r label shorter avoid clean X Y (disjoint X Y xSub ySub) xPaths yPaths)
  rw [hEdges,edges,ht,xSize,ySize] at cap2
  have charge : 5*(2*m-(4-1)-(4-1))=170 := by rw [exactM]
  rw [charge,ha,hb] at cap2
  norm_num [widePack] at cap2
  omega

#print axioms excludes
end Erdos556External.C13Order45PurePentagons
