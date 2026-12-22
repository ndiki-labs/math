module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r83 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready83 : r83.valid (C28ChordBounds.chord 10141282173668590862370938814502)=true :=
  C28LongCover.complete r83 (C28ChordBounds.chord 10141282173668590862370938814502) (by decide +kernel) (C28LongCover.check_sound r83 (by decide +kernel))
theorem value83 : Target.{u} 7 10141282173668590862370938814502 10141282173668599869638921420902 :=
  C28LongNumeric.leaf r83 (by decide) (by decide) ready83 (by decide +kernel) (by decide +kernel)
theorem value102 : Target.{u} 7 10141282173668590862370938814630 10141282173668599869570201944294 :=
  C28LongNumeric.leaf r83 (by decide) (by decide) ready83 (by decide +kernel) (by decide +kernel)
private def r84 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready84 : r84.valid (C28ChordBounds.chord 10141436916173501534905301205030)=true :=
  C28LongCover.complete r84 (C28ChordBounds.chord 10141436916173501534905301205030) (by decide +kernel) (C28LongCover.check_sound r84 (by decide +kernel))
theorem value84 : Target.{u} 7 10141436916173501534905301205030 10141436916173510542104564334694 :=
  C28LongNumeric.leaf r84 (by decide) (by decide) ready84 (by decide +kernel) (by decide +kernel)
private def r85 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready85 : r85.valid (C28ChordBounds.chord 10141436916173501534974020681762)=true :=
  C28LongCover.complete r85 (C28ChordBounds.chord 10141436916173501534974020681762) (by decide +kernel) (C28LongCover.check_sound r85 (by decide +kernel))
theorem value85 : Target.{u} 7 10141436916173501534974020681766 10141436916173501534974029070438 :=
  C28LongNumeric.leaf r85 (by decide) (by decide) ready85 (by decide +kernel) (by decide +kernel)
theorem value100 : Target.{u} 7 10141436916173501534974020681890 10141436916173501534974029070562 :=
  C28LongNumeric.leaf r85 (by decide) (by decide) ready85 (by decide +kernel) (by decide +kernel)
private def r88 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31197308256⟩,⟨(1,4),31761582096⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready88 : r88.valid (C28ChordBounds.chord 10141282176029774103805761421378)=true :=
  C28LongCover.complete r88 (C28ChordBounds.chord 10141282176029774103805761421378) (by decide +kernel) (C28LongCover.check_sound r88 (by decide +kernel))
theorem value88 : Target.{u} 7 10141282176029774103805761421410 10141436918534684776408851677286 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value96 : Target.{u} 7 10141282176029774103805761421506 10141436918534684776408851677382 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value116 : Target.{u} 7 10141282176029774103805761421538 10141436918534684776408851677414 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value124 : Target.{u} 7 10141282176029774104355517235266 10141436918534684776958607491142 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value146 : Target.{u} 7 10141282176029774104355517235298 10141436918534684776958607491174 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value164 : Target.{u} 7 10141282176029774104355517235394 10141436918534684776958607491270 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
theorem value199 : Target.{u} 7 10141282176029774104355517235426 10141436918534684776958607491302 :=
  C28LongNumeric.leaf r88 (by decide) (by decide) ready88 (by decide +kernel) (by decide +kernel)
private def r91 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready91 : r91.valid (C28ChordBounds.chord 10141282173668590862370938814470)=true :=
  C28LongCover.complete r91 (C28ChordBounds.chord 10141282173668590862370938814470) (by decide +kernel) (C28LongCover.check_sound r91 (by decide +kernel))
theorem value91 : Target.{u} 7 10141282173668590862370938814598 10141282173668599869638921420998 :=
  C28LongNumeric.leaf r91 (by decide) (by decide) ready91 (by decide +kernel) (by decide +kernel)
private def r92 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready92 : r92.valid (C28ChordBounds.chord 10141436916173501534905301204998)=true :=
  C28LongCover.complete r92 (C28ChordBounds.chord 10141436916173501534905301204998) (by decide +kernel) (C28LongCover.check_sound r92 (by decide +kernel))
theorem value92 : Target.{u} 7 10141436916173501534905301205126 10141436916173510542104564334790 :=
  C28LongNumeric.leaf r92 (by decide) (by decide) ready92 (by decide +kernel) (by decide +kernel)
private def r99 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready99 : r99.valid (C28ChordBounds.chord 10141436916173501534905301205026)=true :=
  C28LongCover.complete r99 (C28ChordBounds.chord 10141436916173501534905301205026) (by decide +kernel) (C28LongCover.check_sound r99 (by decide +kernel))
theorem value99 : Target.{u} 7 10141436916173501534905301205154 10141436916173510542104564334818 :=
  C28LongNumeric.leaf r99 (by decide) (by decide) ready99 (by decide +kernel) (by decide +kernel)
private def r103 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready103 : r103.valid (C28ChordBounds.chord 10141282173668590862439658291234)=true :=
  C28LongCover.complete r103 (C28ChordBounds.chord 10141282173668590862439658291234) (by decide +kernel) (C28LongCover.check_sound r103 (by decide +kernel))
theorem value103 : Target.{u} 7 10141282173668590862439658291366 10141282173668590862439666680038 :=
  C28LongNumeric.leaf r103 (by decide) (by decide) ready103 (by decide +kernel) (by decide +kernel)
private def r105 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready105 : r105.valid (C28ChordBounds.chord 10141436916173501534905301205030)=true :=
  C28LongCover.complete r105 (C28ChordBounds.chord 10141436916173501534905301205030) (by decide +kernel) (C28LongCover.check_sound r105 (by decide +kernel))
theorem value105 : Target.{u} 7 10141436916173501534905301205158 10141436916173501534905309593830 :=
  C28LongNumeric.leaf r105 (by decide) (by decide) ready105 (by decide +kernel) (by decide +kernel)
private def r106 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready106 : r106.valid (C28ChordBounds.chord 10141282173668599869570193555462)=true :=
  C28LongCover.complete r106 (C28ChordBounds.chord 10141282173668599869570193555462) (by decide +kernel) (C28LongCover.check_sound r106 (by decide +kernel))
theorem value106 : Target.{u} 7 10141436916173510542104555946150 10141436916173510542104564334822 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value135 : Target.{u} 7 10141436916173510542654311759974 10141436916173510542654311759974 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value157 : Target.{u} 7 10141436916173510542654311760070 10141436916173510542654311760070 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value180 : Target.{u} 7 10141282173668599870119949369574 10141282173668599870119949369574 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value185 : Target.{u} 7 10141436916173510542654311760102 10141436916173510542654311760102 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value226 : Target.{u} 7 10141436916173510542104555946126 10141436916173510542104555946190 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
theorem value256 : Target.{u} 7 10141282173668599869570193555630 10141282173668599869570193555694 :=
  C28LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
private def r107 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810794576⟩,⟨(3,4),31764001296⟩,⟨(3,6),31516213776⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready107 : r107.valid (C28ChordBounds.chord 10141436916173501534974020681762)=true :=
  C28LongCover.complete r107 (C28ChordBounds.chord 10141436916173501534974020681762) (by decide +kernel) (C28LongCover.check_sound r107 (by decide +kernel))
theorem value107 : Target.{u} 7 10141436916173501534974020681894 10141436916173501534974029070502 :=
  C28LongNumeric.leaf r107 (by decide) (by decide) ready107 (by decide +kernel) (by decide +kernel)
theorem value108 : Target.{u} 7 10141436916173501534974020681958 10141436916173501534974020681958 :=
  C28LongNumeric.leaf r107 (by decide) (by decide) ready107 (by decide +kernel) (by decide +kernel)
private def r109 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),1,31764063104⟩]⟩,⟨[⟨(0,4),1898136928,0,3⟩],[]⟩]⟩
private theorem ready109 : r109.valid (C28ChordBounds.chord 10141282173668590862439666679874)=true :=
  C28LongCover.complete r109 (C28ChordBounds.chord 10141282173668590862439666679874) (by decide +kernel) (C28LongCover.check_sound r109 (by decide +kernel))
theorem value109 : Target.{u} 7 10141436916173501534974029070566 10141436916173501534974029070566 :=
  C28LongNumeric.leaf r109 (by decide) (by decide) ready109 (by decide +kernel) (by decide +kernel)
theorem value139 : Target.{u} 7 10141436916173501535523784884326 10141436916173501535523784884326 :=
  C28LongNumeric.leaf r109 (by decide) (by decide) ready109 (by decide +kernel) (by decide +kernel)
theorem value174 : Target.{u} 7 10141436916173501535523784884450 10141436916173501535523784884450 :=
  C28LongNumeric.leaf r109 (by decide) (by decide) ready109 (by decide +kernel) (by decide +kernel)
theorem value189 : Target.{u} 7 10141436916173501535523784884454 10141436916173501535523784884454 :=
  C28LongNumeric.leaf r109 (by decide) (by decide) ready109 (by decide +kernel) (by decide +kernel)
private def r112 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready112 : r112.valid (C28ChordBounds.chord 10141282176029774103874480898050)=true :=
  C28LongCover.complete r112 (C28ChordBounds.chord 10141282176029774103874480898050) (by decide +kernel) (C28LongCover.check_sound r112 (by decide +kernel))
theorem value112 : Target.{u} 7 10141282176029774103874480898210 10141436918534684776408843288742 :=
  C28LongNumeric.leaf r112 (by decide) (by decide) ready112 (by decide +kernel) (by decide +kernel)
theorem value142 : Target.{u} 7 10141282176029774104424236711970 10141436918534684776958599102502 :=
  C28LongNumeric.leaf r112 (by decide) (by decide) ready112 (by decide +kernel) (by decide +kernel)
theorem value162 : Target.{u} 7 10141282176029774104424236712066 10141282176029774104424245100678 :=
  C28LongNumeric.leaf r112 (by decide) (by decide) ready112 (by decide +kernel) (by decide +kernel)
theorem value194 : Target.{u} 7 10141282176029774104424236712098 10141282176029774104424236712102 :=
  C28LongNumeric.leaf r112 (by decide) (by decide) ready112 (by decide +kernel) (by decide +kernel)
private def r113 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready113 : r113.valid (C28ChordBounds.chord 10141282176029774103874489286690)=true :=
  C28LongCover.complete r113 (C28ChordBounds.chord 10141282176029774103874489286690) (by decide +kernel) (C28LongCover.check_sound r113 (by decide +kernel))
theorem value113 : Target.{u} 7 10141282176029774103874489286818 10141436918534684776408851677346 :=
  C28LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
theorem value143 : Target.{u} 7 10141282176029774104424245100578 10141436918534684776958607491106 :=
  C28LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
private def r115 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready115 : r115.valid (C28ChordBounds.chord 10141436918534684776408843288578)=true :=
  C28LongCover.complete r115 (C28ChordBounds.chord 10141436918534684776408843288578) (by decide +kernel) (C28LongCover.check_sound r115 (by decide +kernel))
private def weave115 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,801⟩
  | 9 => ⟨2,801⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,213505⟩
  | 14 => ⟨2,1057⟩
  | 15 => ⟨2,1057⟩
  | 16 => ⟨3,16897⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1649⟩
  | 21 => ⟨2,1649⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,291⟩
  | 39 => ⟨2,291⟩
  | 40 => ⟨3,4131⟩
  | 41 => ⟨4,94243⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1059⟩
  | 52 => ⟨3,17699⟩
  | 53 => ⟨4,282659⟩
  | 57 => ⟨3,25891⟩
  | 58 => ⟨3,25891⟩
  | 59 => ⟨4,413731⟩
  | 74 => ⟨2,292⟩
  | 75 => ⟨2,292⟩
  | 76 => ⟨3,4132⟩
  | 77 => ⟨4,94244⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,804⟩
  | 82 => ⟨3,12884⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,25892⟩
  | 95 => ⟨4,413732⟩
  | 110 => ⟨2,374⟩
  | 111 => ⟨2,374⟩
  | 112 => ⟨3,4182⟩
  | 113 => ⟨4,73814⟩
  | 117 => ⟨3,12886⟩
  | 118 => ⟨3,12886⟩
  | 119 => ⟨4,204886⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,16982⟩
  | 125 => ⟨4,270422⟩
  | _ => ⟨0,0⟩
theorem value115 : Target.{u} 7 10141436918534684776408851677350 10141436918534684776408851677350 :=
  of_rule r115 (C28Q7Pressure.specialCP r115) (C28LongRuleMono.from_mask r115 ready115 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436918534684776408851677350 r115 (by decide +kernel) (by decide +kernel)
      true weave115 (by decide +kernel))
private def weave145 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,801⟩
  | 9 => ⟨2,801⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,213505⟩
  | 14 => ⟨2,1057⟩
  | 15 => ⟨2,1057⟩
  | 16 => ⟨3,16897⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1649⟩
  | 21 => ⟨2,1649⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,291⟩
  | 39 => ⟨2,291⟩
  | 40 => ⟨3,4131⟩
  | 41 => ⟨4,95267⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1059⟩
  | 52 => ⟨3,17699⟩
  | 53 => ⟨4,282659⟩
  | 57 => ⟨3,25891⟩
  | 58 => ⟨3,25891⟩
  | 59 => ⟨4,413731⟩
  | 74 => ⟨2,292⟩
  | 75 => ⟨2,292⟩
  | 76 => ⟨3,4132⟩
  | 77 => ⟨4,66852⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,804⟩
  | 82 => ⟨3,12884⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,25892⟩
  | 95 => ⟨4,413732⟩
  | 110 => ⟨2,374⟩
  | 111 => ⟨2,374⟩
  | 112 => ⟨3,4182⟩
  | 113 => ⟨4,73814⟩
  | 117 => ⟨3,12886⟩
  | 118 => ⟨3,12886⟩
  | 119 => ⟨4,204886⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,16982⟩
  | 125 => ⟨4,270422⟩
  | _ => ⟨0,0⟩
theorem value145 : Target.{u} 7 10141436918534684776958607491110 10141436918534684776958607491110 :=
  of_rule r115 (C28Q7Pressure.specialCP r115) (C28LongRuleMono.from_mask r115 ready115 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436918534684776958607491110 r115 (by decide +kernel) (by decide +kernel)
      true weave145 (by decide +kernel))
theorem value195 : Target.{u} 7 10141436918534684776958599102626 10141436918534684776958599102630 :=
  C28LongNumeric.leaf r115 (by decide) (by decide) ready115 (by decide +kernel) (by decide +kernel)
private def weave197 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,801⟩
  | 9 => ⟨2,801⟩
  | 10 => ⟨3,13345⟩
  | 11 => ⟨4,206081⟩
  | 14 => ⟨2,1057⟩
  | 15 => ⟨2,1057⟩
  | 16 => ⟨3,17665⟩
  | 17 => ⟨4,271617⟩
  | 20 => ⟨2,1649⟩
  | 21 => ⟨2,1649⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,423169⟩
  | 38 => ⟨2,291⟩
  | 39 => ⟨2,291⟩
  | 40 => ⟨3,5923⟩
  | 41 => ⟨4,95267⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1059⟩
  | 52 => ⟨3,17699⟩
  | 53 => ⟨4,291107⟩
  | 57 => ⟨3,25891⟩
  | 58 => ⟨3,25891⟩
  | 59 => ⟨4,422179⟩
  | 74 => ⟨2,292⟩
  | 75 => ⟨2,292⟩
  | 76 => ⟨3,5924⟩
  | 77 => ⟨4,66852⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,804⟩
  | 82 => ⟨3,12884⟩
  | 83 => ⟨4,206676⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,25892⟩
  | 95 => ⟨4,422180⟩
  | 110 => ⟨2,374⟩
  | 111 => ⟨2,374⟩
  | 112 => ⟨3,4182⟩
  | 113 => ⟨4,94294⟩
  | 117 => ⟨3,12886⟩
  | 118 => ⟨3,12886⟩
  | 119 => ⟨4,213590⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,16982⟩
  | 125 => ⟨4,290902⟩
  | _ => ⟨0,0⟩
theorem value197 : Target.{u} 7 10141436918534684776958607491234 10141436918534684776958607491234 :=
  of_rule r115 (C28Q7Pressure.specialCP r115) (C28LongRuleMono.from_mask r115 ready115 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436918534684776958607491234 r115 (by decide +kernel) (by decide +kernel)
      true weave197 (by decide +kernel))
private def weave198 (a b : Fin 4) (d : Fin 6) : C28Q7Pressure.ShortPath :=
  match 36*a.val+6*b.val+d.val with
  | 8 => ⟨2,801⟩
  | 9 => ⟨2,801⟩
  | 10 => ⟨3,12801⟩
  | 11 => ⟨4,213505⟩
  | 14 => ⟨2,1057⟩
  | 15 => ⟨2,1057⟩
  | 16 => ⟨3,16897⟩
  | 17 => ⟨4,274945⟩
  | 20 => ⟨2,1649⟩
  | 21 => ⟨2,1649⟩
  | 22 => ⟨3,25857⟩
  | 23 => ⟨4,414209⟩
  | 38 => ⟨2,291⟩
  | 39 => ⟨2,291⟩
  | 40 => ⟨3,4131⟩
  | 41 => ⟨4,94243⟩
  | 49 => ⟨1,67⟩
  | 50 => ⟨1,67⟩
  | 51 => ⟨2,1059⟩
  | 52 => ⟨3,17699⟩
  | 53 => ⟨4,282659⟩
  | 57 => ⟨3,25891⟩
  | 58 => ⟨3,25891⟩
  | 59 => ⟨4,413731⟩
  | 74 => ⟨2,292⟩
  | 75 => ⟨2,292⟩
  | 76 => ⟨3,4132⟩
  | 77 => ⟨4,94244⟩
  | 79 => ⟨1,52⟩
  | 80 => ⟨1,52⟩
  | 81 => ⟨2,804⟩
  | 82 => ⟨3,12884⟩
  | 83 => ⟨4,204884⟩
  | 92 => ⟨2,1620⟩
  | 93 => ⟨2,1620⟩
  | 94 => ⟨3,25892⟩
  | 95 => ⟨4,413732⟩
  | 110 => ⟨2,374⟩
  | 111 => ⟨2,374⟩
  | 112 => ⟨3,4182⟩
  | 113 => ⟨4,73814⟩
  | 117 => ⟨3,12886⟩
  | 118 => ⟨3,12886⟩
  | 119 => ⟨4,204886⟩
  | 122 => ⟨2,1110⟩
  | 123 => ⟨2,1110⟩
  | 124 => ⟨3,16982⟩
  | 125 => ⟨4,270422⟩
  | _ => ⟨0,0⟩
theorem value198 : Target.{u} 7 10141436918534684776958607491238 10141436918534684776958607491238 :=
  of_rule r115 (C28Q7Pressure.specialCP r115) (C28LongRuleMono.from_mask r115 ready115 (by decide +kernel)) (by decide +kernel)
    (C28Q7Pressure.special_bound 10141436918534684776958607491238 r115 (by decide +kernel) (by decide +kernel)
      true weave198 (by decide +kernel))
private def r118 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready118 : r118.valid (C28ChordBounds.chord 10141282173668590862920694628354)=true :=
  C28LongCover.complete r118 (C28ChordBounds.chord 10141282173668590862920694628354) (by decide +kernel) (C28LongCover.check_sound r118 (by decide +kernel))
theorem value118 : Target.{u} 7 10141282173668590862920694628354 10141436916173510542723039625282 :=
  C28LongNumeric.leaf r118 (by decide) (by decide) ready118 (by decide +kernel) (by decide +kernel)
theorem value126 : Target.{u} 7 10141282173668590862920694628386 10141282173668599870188677234786 :=
  C28LongNumeric.leaf r118 (by decide) (by decide) ready118 (by decide +kernel) (by decide +kernel)
theorem value148 : Target.{u} 7 10141282173668590862920694628482 10141282173668599870188677234882 :=
  C28LongNumeric.leaf r118 (by decide) (by decide) ready118 (by decide +kernel) (by decide +kernel)
theorem value166 : Target.{u} 7 10141282173668590862920694628514 10141282173668599870119957758178 :=
  C28LongNumeric.leaf r118 (by decide) (by decide) ready118 (by decide +kernel) (by decide +kernel)
theorem value272 : Target.{u} 7 10141282173668590862920694628522 10141282176029774104355517235434 :=
  C28LongNumeric.leaf r118 (by decide) (by decide) ready118 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
