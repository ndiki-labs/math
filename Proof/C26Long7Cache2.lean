module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r60 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31511052816⟩,⟨(2,5),31730270736⟩,⟨(2,6),31477629456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready60 : r60.valid (C28ChordBounds.chord 10141436916173519549166371733506)=true :=
  C28LongCover.complete r60 (C28ChordBounds.chord 10141436916173519549166371733506) (by decide +kernel) (C28LongCover.check_sound r60 (by decide +kernel))
theorem value60 : Target.{u} 7 10141436916173519549166371733506 10141436919715303419067620917474 :=
  C26LongNumeric.leaf r60 (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
theorem value154 : Target.{u} 7 10141436916173519549303810686978 10141436918534711798487656431846 :=
  C26LongNumeric.leaf r60 (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
theorem value201 : Target.{u} 7 10141436916173519549166371733514 10141436918534711798350209089774 :=
  C26LongNumeric.leaf r60 (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
private def r61 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31728097296⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,4),(2,4),1,31728420880⟩]⟩]⟩
private theorem ready61 : r61.valid (C28ChordBounds.chord 10141282173668608876700728819714)=true :=
  C28LongCover.complete r61 (C28ChordBounds.chord 10141282173668608876700728819714) (by decide +kernel) (C28LongCover.check_sound r61 (by decide +kernel))
theorem value61 : Target.{u} 7 10141282173668608876700728819714 10141436919715303419136340394210 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
theorem value155 : Target.{u} 7 10141282173668608876838167773186 10141436918534711798556375908582 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
theorem value361 : Target.{u} 7 10141282173668608876700728819730 10141436919715294411799655612670 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
private def r62 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,4),30370321536⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(1,4),2,508224938880⟩,⟨(0,3),(2,4),2,486023717760⟩,⟨(1,4),(2,4),1,31728420880⟩]⟩]⟩
private theorem ready62 : r62.valid (C28ChordBounds.chord 10141282173668608876632017731586)=true :=
  C28LongCover.complete r62 (C28ChordBounds.chord 10141282173668608876632017731586) (by decide +kernel) (C28LongCover.check_sound r62 (by decide +kernel))
theorem value62 : Target.{u} 7 10141282173668608876632017731586 10141436919715303419136348782818 :=
  C26LongNumeric.leaf r62 (by decide) (by decide) ready62 (by decide +kernel) (by decide +kernel)
theorem value162 : Target.{u} 7 10141282173668608876632018780162 10141282177210383739402732699810 :=
  C26LongNumeric.leaf r62 (by decide) (by decide) ready62 (by decide +kernel) (by decide +kernel)
private def r63 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31730270496⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(2,4),1,31728420880⟩,⟨(1,4),(3,5),2,508302754080⟩,⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready63 : r63.valid (C28ChordBounds.chord 10141282173668608876632009342982)=true :=
  C28LongCover.complete r63 (C28ChordBounds.chord 10141282173668608876632009342982) (by decide +kernel) (C28LongCover.check_sound r63 (by decide +kernel))
theorem value63 : Target.{u} 7 10141282173668608876632009342982 10141436919715303419136348782822 :=
  C26LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
theorem value200 : Target.{u} 7 10141282173668608876632009342990 10141282176029801125815846699246 :=
  C26LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
private def r90 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready90 : r90.valid (C28ChordBounds.chord 10141436916173501534905301205030)=true :=
  C28LongCover.complete r90 (C28ChordBounds.chord 10141436916173501534905301205030) (by decide +kernel) (C28LongCover.check_sound r90 (by decide +kernel))
theorem value90 : Target.{u} 7 10141436916173501534905301205158 10141436916173510542104564334822 :=
  C26LongNumeric.leaf r90 (by decide) (by decide) ready90 (by decide +kernel) (by decide +kernel)
theorem value242 : Target.{u} 7 10141436916173501534905301205166 10141436918534684776340123812078 :=
  C26LongNumeric.leaf r90 (by decide) (by decide) ready90 (by decide +kernel) (by decide +kernel)
private def r110 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready110 : r110.valid (C28ChordBounds.chord 10141436916173501535455057018886)=true :=
  C28LongCover.complete r110 (C28ChordBounds.chord 10141436916173501535455057018886) (by decide +kernel) (C28LongCover.check_sound r110 (by decide +kernel))
theorem value110 : Target.{u} 7 10141436916173501535455057019014 10141436916173510542654320148678 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value111 : Target.{u} 7 10141436916173501535523776495750 10141436916173501535523784884422 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value120 : Target.{u} 7 10141436916173501535455057018918 10141436916173510542654320148582 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value121 : Target.{u} 7 10141436916173501535523776495654 10141436916173501535523784884326 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value134 : Target.{u} 7 10141436916173501535455057019046 10141436916173510542654320148710 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value135 : Target.{u} 7 10141436916173501535523776495782 10141436916173501535523784884454 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value139 : Target.{u} 7 10141436918534684776889879625734 10141436918534684776958607491110 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value147 : Target.{u} 7 10141436918534684776889879625862 10141436918534684776958607491238 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value219 : Target.{u} 7 10141436916173501535455057018926 10141436918534684776889879625838 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value233 : Target.{u} 7 10141436916173501535455057019022 10141436918534684776889879625934 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
theorem value257 : Target.{u} 7 10141436916173501535455057019054 10141436918534684776889879625966 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
private def r127 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),30627022176⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready127 : r127.valid (C28ChordBounds.chord 10141436916173501535455057018946)=true :=
  C28LongCover.complete r127 (C28ChordBounds.chord 10141436916173501535455057018946) (by decide +kernel) (C28LongCover.check_sound r127 (by decide +kernel))
theorem value127 : Target.{u} 7 10141436916173501535455057019106 10141436916173510542654320148706 :=
  C26LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
theorem value255 : Target.{u} 7 10141436916173501535455057019114 10141436918534684776889879625962 :=
  C26LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
private def r131 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30370203216⟩],[]⟩
private theorem ready131 : r131.valid (C28ChordBounds.chord 10141282173668590862920703016998)=true :=
  C28LongCover.complete r131 (C28ChordBounds.chord 10141282173668590862920703016998) (by decide +kernel) (C28LongCover.check_sound r131 (by decide +kernel))
theorem value131 : Target.{u} 7 10141282173668590862920703017126 10141282173668590862989422493926 :=
  C26LongNumeric.leaf r131 (by decide) (by decide) ready131 (by decide +kernel) (by decide +kernel)
private def r150 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31694603136⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282662416⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready150 : r150.valid (C28ChordBounds.chord 10141282173668590862370943008770)=true :=
  C28LongCover.complete r150 (C28ChordBounds.chord 10141282173668590862370943008770) (by decide +kernel) (C28LongCover.check_sound r150 (by decide +kernel))
theorem value150 : Target.{u} 7 10141282173668590862370943008770 10141436918534693783608110612678 :=
  C26LongNumeric.leaf r150 (by decide) (by decide) ready150 (by decide +kernel) (by decide +kernel)
private def r151 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31694603136⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1980904528,0,2⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready151 : r151.valid (C28ChordBounds.chord 10141282173668590862370943008802)=true :=
  C28LongCover.complete r151 (C28ChordBounds.chord 10141282173668590862370943008802) (by decide +kernel) (C28LongCover.check_sound r151 (by decide +kernel))
theorem value151 : Target.{u} 7 10141282173668590862370943008802 10141436918534693783608110612710 :=
  C26LongNumeric.leaf r151 (by decide) (by decide) ready151 (by decide +kernel) (by decide +kernel)
private def r152 : Rule 7 := ⟨1,1916032528,5,344865,1,5,[⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(1,3),(4,6),2,509294557200⟩]⟩,⟨[⟨(1,5),1916032528,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready152 : r152.valid (C28ChordBounds.chord 10141282173668590862920698822658)=true :=
  C28LongCover.complete r152 (C28ChordBounds.chord 10141282173668590862920698822658) (by decide +kernel) (C28LongCover.check_sound r152 (by decide +kernel))
theorem value152 : Target.{u} 7 10141282173668590862920698822658 10141436918534693784157866426598 :=
  C26LongNumeric.leaf r152 (by decide) (by decide) ready152 (by decide +kernel) (by decide +kernel)
private def r153 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1983140368,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready153 : r153.valid (C28ChordBounds.chord 10141282173668608876769448296450)=true :=
  C28LongCover.complete r153 (C28ChordBounds.chord 10141282173668608876769448296450) (by decide +kernel) (C28LongCover.check_sound r153 (by decide +kernel))
theorem value153 : Target.{u} 7 10141282173668608876769448296450 10141282176029801125953294041318 :=
  C26LongNumeric.leaf r153 (by decide) (by decide) ready153 (by decide +kernel) (by decide +kernel)
theorem value260 : Target.{u} 7 10141282173668608876769448296458 10141436918534711798487643848942 :=
  C26LongNumeric.leaf r153 (by decide) (by decide) ready153 (by decide +kernel) (by decide +kernel)
private def r156 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(3,6),31813030416⟩,⟨(3,7),32267194896⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(5,7),32302707216⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(4,6),(4,7),1,32556601872⟩]⟩]⟩
private theorem ready156 : r156.valid (C28ChordBounds.chord 10141282174849182483088350117890)=true :=
  C28LongCover.complete r156 (C28ChordBounds.chord 10141282174849182483088350117890) (by decide +kernel) (C28LongCover.check_sound r156 (by decide +kernel))
theorem value156 : Target.{u} 7 10141282174849182483088350117890 10141436919715303419273787212006 :=
  C26LongNumeric.leaf r156 (by decide) (by decide) ready156 (by decide +kernel) (by decide +kernel)
theorem value165 : Target.{u} 7 10141282174849182483088351166466 10141282177210383739540171653282 :=
  C26LongNumeric.leaf r156 (by decide) (by decide) ready156 (by decide +kernel) (by decide +kernel)
private def r157 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31761446016⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,3),(1,3),1,31761470336⟩]⟩]⟩
private theorem ready157 : r157.valid (C28ChordBounds.chord 10141282173668590862370939338754)=true :=
  C28LongCover.complete r157 (C28ChordBounds.chord 10141282173668590862370939338754) (by decide +kernel) (C28LongCover.check_sound r157 (by decide +kernel))
theorem value157 : Target.{u} 7 10141282173668590862370939338754 10141436919715303419273787736294 :=
  C26LongNumeric.leaf r157 (by decide) (by decide) ready157 (by decide +kernel) (by decide +kernel)
theorem value164 : Target.{u} 7 10141282173668590862370940387330 10141282176029792118822760349858 :=
  C26LongNumeric.leaf r157 (by decide) (by decide) ready157 (by decide +kernel) (by decide +kernel)
theorem value268 : Target.{u} 7 10141282173668590862370939338762 10141436918534711798487648567534 :=
  C26LongNumeric.leaf r157 (by decide) (by decide) ready157 (by decide +kernel) (by decide +kernel)
private def r158 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready158 : r158.valid (C28ChordBounds.chord 10141282173668590862233500909570)=true :=
  C28LongCover.complete r158 (C28ChordBounds.chord 10141282173668590862233500909570) (by decide +kernel) (C28LongCover.check_sound r158 (by decide +kernel))
theorem value158 : Target.{u} 7 10141282173668590862233500909570 10141282177210365725004214829218 :=
  C26LongNumeric.leaf r158 (by decide) (by decide) ready158 (by decide +kernel) (by decide +kernel)
theorem value159 : Target.{u} 7 10141282173668590862233509298178 10141282177210365725004223217794 :=
  C26LongNumeric.leaf r158 (by decide) (by decide) ready158 (by decide +kernel) (by decide +kernel)
private def r160 : Rule 7 := ⟨1,1985229328,5,406032,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(2,6),30403626576⟩,⟨(3,6),31812883536⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩]⟩
private theorem ready160 : r160.valid (C28ChordBounds.chord 10141282173668590862233509298210)=true :=
  C28LongCover.complete r160 (C28ChordBounds.chord 10141282173668590862233509298210) (by decide +kernel) (C28LongCover.check_sound r160 (by decide +kernel))
theorem value160 : Target.{u} 7 10141282173668590862233509298210 10141282177210365725004223217826 :=
  C26LongNumeric.leaf r160 (by decide) (by decide) ready160 (by decide +kernel) (by decide +kernel)
private def r161 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,5),31727895936⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(2,7),32249369616⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready161 : r161.valid (C28ChordBounds.chord 10141282173668608876632010391554)=true :=
  C28LongCover.complete r161 (C28ChordBounds.chord 10141282173668608876632010391554) (by decide +kernel) (C28LongCover.check_sound r161 (by decide +kernel))
theorem value161 : Target.{u} 7 10141282173668608876632010391554 10141282177210383739402724311202 :=
  C26LongNumeric.leaf r161 (by decide) (by decide) ready161 (by decide +kernel) (by decide +kernel)
private def r163 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1985098768,0,2⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready163 : r163.valid (C28ChordBounds.chord 10141282173668590862370939863042)=true :=
  C28LongCover.complete r163 (C28ChordBounds.chord 10141282173668590862370939863042) (by decide +kernel) (C28LongCover.check_sound r163 (by decide +kernel))
theorem value163 : Target.{u} 7 10141282173668590862370939863042 10141282176029792118822759825570 :=
  C26LongNumeric.leaf r163 (by decide) (by decide) ready163 (by decide +kernel) (by decide +kernel)
private def r166 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31767741216⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767871776⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready166 : r166.valid (C28ChordBounds.chord 10141282173668590862233500909574)=true :=
  C28LongCover.complete r166 (C28ChordBounds.chord 10141282173668590862233500909574) (by decide +kernel) (C28LongCover.check_sound r166 (by decide +kernel))
theorem value166 : Target.{u} 7 10141282173668590862233500909574 10141282177210383739540171128998 :=
  C26LongNumeric.leaf r166 (by decide) (by decide) ready166 (by decide +kernel) (by decide +kernel)
theorem value270 : Target.{u} 7 10141282173668590862233500909582 10141436918534702791150955921646 :=
  C26LongNumeric.leaf r166 (by decide) (by decide) ready166 (by decide +kernel) (by decide +kernel)
private def r167 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(1,5),31767741216⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767871776⟩,⟨(4,5),31767933456⟩],[]⟩
private theorem ready167 : r167.valid (C28ChordBounds.chord 10141282173668590862233501433862)=true :=
  C28LongCover.complete r167 (C28ChordBounds.chord 10141282173668590862233501433862) (by decide +kernel) (C28LongCover.check_sound r167 (by decide +kernel))
theorem value167 : Target.{u} 7 10141282173668590862233501433862 10141282177210383739540171653286 :=
  C26LongNumeric.leaf r167 (by decide) (by decide) ready167 (by decide +kernel) (by decide +kernel)
private def r168 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32264766816⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,5),(3,6),1,31830070288⟩,⟨(3,5),(4,7),2,520783889760⟩,⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready168 : r168.valid (C28ChordBounds.chord 10141282173668590862233500909634)=true :=
  C28LongCover.complete r168 (C28ChordBounds.chord 10141282173668590862233500909634) (by decide +kernel) (C28LongCover.check_sound r168 (by decide +kernel))
theorem value168 : Target.{u} 7 10141282173668590862233500909634 10141282177210383738990415839462 :=
  C26LongNumeric.leaf r168 (by decide) (by decide) ready168 (by decide +kernel) (by decide +kernel)
private def r169 : Rule 7 := ⟨1,1985229328,5,484657,1,7,[⟨(1,3),30660445536⟩,⟨(1,5),30656267616⟩,⟨(1,6),30656522256⟩,⟨(1,7),32231343456⟩,⟨(3,5),30622844256⟩,⟨(3,6),30660776976⟩,⟨(3,7),32264766816⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready169 : r169.valid (C28ChordBounds.chord 10141282173668590862783256723522)=true :=
  C28LongCover.complete r169 (C28ChordBounds.chord 10141282173668590862783256723522) (by decide +kernel) (C28LongCover.check_sound r169 (by decide +kernel))
theorem value169 : Target.{u} 7 10141282173668590862783256723522 10141282177210383739540171653350 :=
  C26LongNumeric.leaf r169 (by decide) (by decide) ready169 (by decide +kernel) (by decide +kernel)
private def r170 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(2,6),31516144656⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(3,5),2,508302754320⟩,⟨(2,4),(3,6),2,504276222480⟩,⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready170 : r170.valid (C28ChordBounds.chord 10141436916173501534767863300098)=true :=
  C28LongCover.complete r170 (C28ChordBounds.chord 10141436916173501534767863300098) (by decide +kernel) (C28LongCover.check_sound r170 (by decide +kernel))
theorem value170 : Target.{u} 7 10141436916173501534767863300098 10141436919715294412074534043878 :=
  C26LongNumeric.leaf r170 (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
private def r171 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31767802896⟩,⟨(2,6),31811916816⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(3,5),(3,6),1,31830070288⟩]⟩]⟩
private theorem ready171 : r171.valid (C28ChordBounds.chord 10141282173668599869432755650562)=true :=
  C28LongCover.complete r171 (C28ChordBounds.chord 10141282173668599869432755650562) (by decide +kernel) (C28LongCover.check_sound r171 (by decide +kernel))
theorem value171 : Target.{u} 7 10141282173668599869432755650562 10141436919715303419205069308134 :=
  C26LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
theorem value271 : Target.{u} 7 10141282173668599869432755650570 10141436918534711798350210662638 :=
  C26LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
theorem value288 : Target.{u} 7 10141282173668635898229774614530 10141436916173564585849854361834 :=
  C26LongNumeric.leaf r171 (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
private def r172 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31762682496⟩,⟨(0,3),31763538816⟩,⟨(0,4),31762551936⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready172 : r172.valid (C28ChordBounds.chord 10141282173668599869501475127298)=true :=
  C28LongCover.complete r172 (C28ChordBounds.chord 10141282173668599869501475127298) (by decide +kernel) (C28LongCover.check_sound r172 (by decide +kernel))
theorem value172 : Target.{u} 7 10141282173668599869501475127298 10141436919715303419273788784870 :=
  C26LongNumeric.leaf r172 (by decide) (by decide) ready172 (by decide +kernel) (by decide +kernel)
private def r193 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),30627022176⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready193 : r193.valid (C28ChordBounds.chord 10141282173668599869982510415946)=true :=
  C28LongCover.complete r193 (C28ChordBounds.chord 10141282173668599869982510415946) (by decide +kernel) (C28LongCover.check_sound r193 (by decide +kernel))
theorem value193 : Target.{u} 7 10141436916173510542516872806634 10141436918534693783951695413482 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
theorem value218 : Target.{u} 7 10141436916173510542654311759978 10141436918534693784089134366826 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
theorem value232 : Target.{u} 7 10141436916173510542654311760074 10141436918534693784089134366922 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
theorem value246 : Target.{u} 7 10141282173668599870119949369578 10141282176029783111554771976426 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
theorem value256 : Target.{u} 7 10141436916173510542654311760106 10141436918534693784089134366954 :=
  C26LongNumeric.leaf r193 (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
private def r195 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready195 : r195.valid (C28ChordBounds.chord 10141436918534684776752440672270)=true :=
  C28LongCover.complete r195 (C28ChordBounds.chord 10141436918534684776752440672270) (by decide +kernel) (C28LongCover.check_sound r195 (by decide +kernel))
theorem value195 : Target.{u} 7 10141436918534684776752440672430 10141436918534684776752440672494 :=
  C26LongNumeric.leaf r195 (by decide) (by decide) ready195 (by decide +kernel) (by decide +kernel)
private def r198 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),1,31764063104⟩]⟩,⟨[⟨(0,4),1980904528,0,2⟩],[]⟩]⟩
private theorem ready198 : r198.valid (C28ChordBounds.chord 10141282173668590862233504055338)=true :=
  C28LongCover.complete r198 (C28ChordBounds.chord 10141282173668590862233504055338) (by decide +kernel) (C28LongCover.check_sound r198 (by decide +kernel))
theorem value198 : Target.{u} 7 10141282173668590862233504055338 10141436918534693783951699607790 :=
  C26LongNumeric.leaf r198 (by decide) (by decide) ready198 (by decide +kernel) (by decide +kernel)
private def r261 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,3),31694603136⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,5),31694804016⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1980912688,0,2⟩,⟨(1,5),1980912688,3,5⟩],[⟨(0,4),(1,5),2,508300506240⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready261 : r261.valid (C28ChordBounds.chord 10141282173668590862370943008778)=true :=
  C28LongCover.complete r261 (C28ChordBounds.chord 10141282173668590862370943008778) (by decide +kernel) (C28LongCover.check_sound r261 (by decide +kernel))
theorem value261 : Target.{u} 7 10141282173668590862370943008778 10141436918534711798487648043246 :=
  C26LongNumeric.leaf r261 (by decide) (by decide) ready261 (by decide +kernel) (by decide +kernel)
private def r267 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),30742496016⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready267 : r267.valid (C28ChordBounds.chord 10141282173668590862783256199170)=true :=
  C28LongCover.complete r267 (C28ChordBounds.chord 10141282173668590862783256199170) (by decide +kernel) (C28LongCover.check_sound r267 (by decide +kernel))
theorem value267 : Target.{u} 7 10141282173668590862783256199178 10141436918534711798350209614062 :=
  C26LongNumeric.leaf r267 (by decide) (by decide) ready267 (by decide +kernel) (by decide +kernel)
private def r269 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1985221168,3,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready269 : r269.valid (C28ChordBounds.chord 10141282173668590862233500909578)=true :=
  C28LongCover.complete r269 (C28ChordBounds.chord 10141282173668590862233500909578) (by decide +kernel) (C28LongCover.check_sound r269 (by decide +kernel))
theorem value269 : Target.{u} 7 10141282173668590862233500909578 10141436918534702791150955921642 :=
  C26LongNumeric.leaf r269 (by decide) (by decide) ready269 (by decide +kernel) (by decide +kernel)
private def r272 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810933296⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1985221168,3,5⟩,⟨(2,6),1985098768,4,6⟩],[⟨(1,5),(2,6),2,509259044880⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready272 : r272.valid (C28ChordBounds.chord 10141282173668590862370939863050)=true :=
  C28LongCover.complete r272 (C28ChordBounds.chord 10141282173668590862370939863050) (by decide +kernel) (C28LongCover.check_sound r272 (by decide +kernel))
theorem value272 : Target.{u} 7 10141282173668590862370939863050 10141436918534711798487649616110 :=
  C26LongNumeric.leaf r272 (by decide) (by decide) ready272 (by decide +kernel) (by decide +kernel)
private def r273 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,6),2,486006942000⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready273 : r273.valid (C28ChordBounds.chord 10141282173668590862233508249610)=true :=
  C28LongCover.complete r273 (C28ChordBounds.chord 10141282173668590862233508249610) (by decide +kernel) (C28LongCover.check_sound r273 (by decide +kernel))
theorem value273 : Target.{u} 7 10141282173668590862233508249610 10141436918534711798350219051246 :=
  C26LongNumeric.leaf r273 (by decide) (by decide) ready273 (by decide +kernel) (by decide +kernel)
private def r274 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30372430896⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready274 : r274.valid (C28ChordBounds.chord 10141282173668590862370947203082)=true :=
  C28LongCover.complete r274 (C28ChordBounds.chord 10141282173668590862370947203082) (by decide +kernel) (C28LongCover.check_sound r274 (by decide +kernel))
theorem value274 : Target.{u} 7 10141282173668590862370947203082 10141436918534711798487658004718 :=
  C26LongNumeric.leaf r274 (by decide) (by decide) ready274 (by decide +kernel) (by decide +kernel)
private def r275 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31748264496⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,4),2,508225009680⟩,⟨(1,3),(2,5),2,507973351440⟩,⟨(2,4),(2,5),1,31768871984⟩]⟩]⟩
private theorem ready275 : r275.valid (C28ChordBounds.chord 10141282174849182482950911164426)=true :=
  C28LongCover.complete r275 (C28ChordBounds.chord 10141282174849182482950911164426) (by decide +kernel) (C28LongCover.check_sound r275 (by decide +kernel))
theorem value275 : Target.{u} 7 10141282174849182482950911164426 10141282177210392746670706917614 :=
  C26LongNumeric.leaf r275 (by decide) (by decide) ready275 (by decide +kernel) (by decide +kernel)
private def r276 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31748264496⟩,⟨(1,6),31480877616⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(3,6),31480885776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,4),2,508225009680⟩,⟨(1,3),(2,5),2,507973351440⟩,⟨(2,4),(2,5),1,31768871984⟩]⟩,⟨[⟨(2,6),1969500688,2,5⟩],[]⟩]⟩
private theorem ready276 : r276.valid (C28ChordBounds.chord 10141436917354093155485273554954)=true :=
  C28LongCover.complete r276 (C28ChordBounds.chord 10141436917354093155485273554954) (by decide +kernel) (C28LongCover.check_sound r276 (by decide +kernel))
theorem value276 : Target.{u} 7 10141436917354093155485273554954 10141436919715303419205069308142 :=
  C26LongNumeric.leaf r276 (by decide) (by decide) ready276 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
