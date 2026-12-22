module
import all TeamC14Shorten
import all C14ThreeAssembled
import all C14FourRecruit
import all C14FourRepeat
import all C14WeakDetour
import all C14Q5CertificatesBook
import all C14FanRecruit

namespace Erdos556External.TeamC14CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem four {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (credit : 12≤δ+surplus) (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ShortExteriorSplice.ExtendsBy P (13-p))
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex j)) :
    OutsideExtension P Q := by
  classical
  have standard : ¬Extends P := by
    rintro ⟨d,lo,hi,T,first,last⟩
    exact noGrowth ⟨d,lo,by omega,T,first,last⟩
  by_contra detour
  obtain ⟨x,y,far,hx,hy,b,c,bc,h1,h2,h3,h4⟩ :=
    C14FourRecruit.recruit G minimum margin credit long roof P Q apart i j gap stock enter leave standard detour noGrowth
  have pairs : (x=0 ∧ y=3) ∨ (x=0 ∧ y=4) ∨ (x=1 ∧ y=3) ∨ (x=1 ∧ y=4) := by omega
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact C14FourRepeat.exclude03 G minimum margin stock credit long roof P Q apart standard detour i j gap enter leave b c bc h1 h2 h3 h4
  · exact C14FourRepeat.exclude04 G minimum margin stock credit long roof P Q apart standard detour i j gap enter leave b c bc h1 h2 h3 h4
  · exact C14FourRepeat.exclude13 G minimum margin stock credit long roof P Q apart standard detour i j gap enter leave b c bc h1 h2 h3 h4
  exact C14FourRepeat.exclude14 G minimum margin stock credit long roof P Q apart standard detour i j gap enter leave b c bc h1 h2 h3 h4

theorem shortDetours : TeamC14CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network pLong roof rLong rSmall special P R apart noGrowth i j gap enter leave
  let d := C14ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,stock,credit,heavy,reach,_,wide,linksFloor,_⟩ := budget order lower
  change order.val+4≤4*d at density
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have casesR : r=3 ∨ r=4 ∨ r=5 := by omega
  rcases casesR with rfl|rfl|rfl
  · exact Or.inr (C14ThreeDetour.extend G minimum margin one stock credit heavy linksFloor reach pLong roof network
      P R apart noGrowth i j (by omega) (fun h=>(wide (by omega)).2.2) enter leave)
  · exact Or.inr (four G minimum margin stock credit pLong roof P R apart noGrowth i j (by omega) enter leave)
  have ⟨eq,high⟩ := special rfl
  obtain ⟨floor,strong,_⟩ := wide high
  exact C14WeakDetour.extend G (by decide) (by decide) C14Q5Certificates.choose
    minimum margin floor credit strong (by omega) (by omega) roof P R apart
    (fun a b=>C14FanRecruit.recruit G minimum margin floor credit strong eq P R apart a b)

theorem close : TeamC14Bicycle.Closer :=
  TeamC14CloseKernel.close shorten shortDetours

#print axioms four
#print axioms close
end Erdos556External.TeamC14CloseDetour
