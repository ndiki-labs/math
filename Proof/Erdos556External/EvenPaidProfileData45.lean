module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 45. -/
namespace Erdos556External.EvenPaidProfileData45

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<179 then
    if s<89 then
      if s<44 then
        if s<22 then
          if s<11 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<8 then
                if s<6 then
                  10
                else
                  15+6*(s-6)
              else
                if s<9 then
                  28
                else
                  36+9*(s-9)
          else
            if s<16 then
              if s<13 then
                55+11*(s-11)
              else
                if s<14 then
                  78
                else
                  91+14*(s-14)
            else
              if s<19 then
                if s<17 then
                  120
                else
                  136+17*(s-17)
              else
                if s<20 then
                  171
                else
                  190+20*(s-20)
        else
          if s<33 then
            if s<27 then
              if s<24 then
                231+22*(s-22)
              else
                if s<25 then
                  276
                else
                  300+25*(s-25)
            else
              if s<30 then
                if s<28 then
                  351
                else
                  378+28*(s-28)
              else
                if s<31 then
                  435
                else
                  465+31*(s-31)
          else
            if s<38 then
              if s<35 then
                528+33*(s-33)
              else
                if s<36 then
                  595
                else
                  630+36*(s-36)
            else
              if s<41 then
                if s<39 then
                  703
                else
                  741+39*(s-39)
              else
                if s<42 then
                  820
                else
                  861+42*(s-42)
      else
        if s<66 then
          if s<55 then
            if s<49 then
              if s<46 then
                946+44*(s-44)
              else
                if s<47 then
                  1035
                else
                  1081+47*(s-47)
            else
              if s<52 then
                if s<50 then
                  1176
                else
                  1225+50*(s-50)
              else
                if s<53 then
                  1326
                else
                  1378+53*(s-53)
          else
            if s<60 then
              if s<57 then
                1485+55*(s-55)
              else
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
            else
              if s<63 then
                if s<61 then
                  1770
                else
                  1830+61*(s-61)
              else
                if s<64 then
                  1953
                else
                  2016+64*(s-64)
        else
          if s<77 then
            if s<71 then
              if s<68 then
                2145+66*(s-66)
              else
                if s<69 then
                  2278
                else
                  2346+69*(s-69)
            else
              if s<74 then
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
              else
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
          else
            if s<83 then
              if s<80 then
                if s<78 then
                  2926
                else
                  3003+78*(s-78)
              else
                if s<81 then
                  3160
                else
                  3240+81*(s-81)
            else
              if s<86 then
                if s<84 then
                  3403
                else
                  3486+84*(s-84)
              else
                if s<87 then
                  3655
                else
                  3741+87*(s-87)
    else
      if s<134 then
        if s<111 then
          if s<100 then
            if s<94 then
              if s<91 then
                3916+1*(s-89)
              else
                if s<92 then
                  3919
                else
                  3922+4*(s-92)
            else
              if s<97 then
                if s<95 then
                  3931
                else
                  3937+7*(s-95)
              else
                if s<98 then
                  3952
                else
                  3961+10*(s-98)
          else
            if s<105 then
              if s<102 then
                3982+12*(s-100)
              else
                if s<103 then
                  4007
                else
                  4021+15*(s-103)
            else
              if s<108 then
                if s<106 then
                  4052
                else
                  4069+18*(s-106)
              else
                if s<109 then
                  4106
                else
                  4126+21*(s-109)
        else
          if s<122 then
            if s<116 then
              if s<113 then
                4169+23*(s-111)
              else
                if s<114 then
                  4216
                else
                  4241+26*(s-114)
            else
              if s<119 then
                if s<117 then
                  4294
                else
                  4322+29*(s-117)
              else
                if s<120 then
                  4381
                else
                  4412+32*(s-120)
          else
            if s<128 then
              if s<125 then
                if s<123 then
                  4477
                else
                  4511+35*(s-123)
              else
                if s<126 then
                  4582
                else
                  4619+38*(s-126)
            else
              if s<131 then
                if s<129 then
                  4696
                else
                  4736+41*(s-129)
              else
                if s<132 then
                  4819
                else
                  4862+44*(s-132)
      else
        if s<156 then
          if s<145 then
            if s<139 then
              if s<136 then
                4951+46*(s-134)
              else
                if s<137 then
                  5044
                else
                  5092+49*(s-137)
            else
              if s<142 then
                if s<140 then
                  5191
                else
                  5242+52*(s-140)
              else
                if s<143 then
                  5347
                else
                  5401+55*(s-143)
          else
            if s<150 then
              if s<147 then
                5512+57*(s-145)
              else
                if s<148 then
                  5627
                else
                  5686+60*(s-148)
            else
              if s<153 then
                if s<151 then
                  5807
                else
                  5869+63*(s-151)
              else
                if s<154 then
                  5996
                else
                  6061+66*(s-154)
        else
          if s<167 then
            if s<161 then
              if s<158 then
                6194+68*(s-156)
              else
                if s<159 then
                  6331
                else
                  6401+71*(s-159)
            else
              if s<164 then
                if s<162 then
                  6544
                else
                  6617+74*(s-162)
              else
                if s<165 then
                  6766
                else
                  6842+77*(s-165)
          else
            if s<173 then
              if s<170 then
                if s<168 then
                  6997
                else
                  7076+80*(s-168)
              else
                if s<171 then
                  7237
                else
                  7319+83*(s-171)
            else
              if s<176 then
                if s<174 then
                  7486
                else
                  7571+86*(s-174)
              else
                if s<177 then
                  7744
                else
                  7832+89*(s-177)
  else
    if s<268 then
      if s<223 then
        if s<201 then
          if s<190 then
            if s<184 then
              if s<181 then
                8095+50*(s-179)
              else
                8196+51*(s-181)
            else
              if s<187 then
                8349+52*(s-184)
              else
                if s<188 then
                  8505
                else
                  8557+53*(s-188)
          else
            if s<195 then
              if s<192 then
                8663+53*(s-190)
              else
                8769+54*(s-192)
            else
              if s<198 then
                if s<196 then
                  8931
                else
                  8985+55*(s-196)
              else
                9095+55*(s-198)
        else
          if s<212 then
            if s<206 then
              if s<203 then
                9261+56*(s-201)
              else
                if s<204 then
                  9373
                else
                  9429+57*(s-204)
            else
              if s<209 then
                9543+57*(s-206)
              else
                9715+58*(s-209)
          else
            if s<217 then
              9889+59*(s-212)
            else
              if s<220 then
                10185+60*(s-217)
              else
                10365+61*(s-220)
      else
        if s<245 then
          if s<234 then
            if s<228 then
              if s<225 then
                10548+61*(s-223)
              else
                10671+62*(s-225)
            else
              if s<231 then
                10857+63*(s-228)
              else
                if s<232 then
                  11046
                else
                  11109+64*(s-232)
          else
            if s<239 then
              if s<236 then
                11237+64*(s-234)
              else
                11365+65*(s-236)
            else
              if s<242 then
                if s<240 then
                  11560
                else
                  11625+66*(s-240)
              else
                11757+66*(s-242)
        else
          if s<256 then
            if s<250 then
              if s<247 then
                11956+67*(s-245)
              else
                if s<248 then
                  12090
                else
                  12157+68*(s-248)
            else
              if s<253 then
                12293+68*(s-250)
              else
                12498+69*(s-253)
          else
            if s<262 then
              if s<259 then
                12705+70*(s-256)
              else
                if s<260 then
                  12915
                else
                  12985+71*(s-260)
            else
              if s<265 then
                13127+71*(s-262)
              else
                13341+72*(s-265)
    else
      if s<313 then
        if s<290 then
          if s<279 then
            if s<273 then
              13557+73*(s-268)
            else
              if s<276 then
                13923+74*(s-273)
              else
                14145+75*(s-276)
          else
            if s<284 then
              if s<281 then
                14370+75*(s-279)
              else
                14521+76*(s-281)
            else
              if s<287 then
                14749+77*(s-284)
              else
                if s<288 then
                  14980
                else
                  15057+78*(s-288)
        else
          if s<301 then
            if s<295 then
              if s<292 then
                15213+78*(s-290)
              else
                15369+79*(s-292)
            else
              if s<298 then
                if s<296 then
                  15606
                else
                  15685+80*(s-296)
              else
                15845+80*(s-298)
          else
            if s<307 then
              if s<304 then
                16086+81*(s-301)
              else
                16329+82*(s-304)
            else
              if s<310 then
                if s<308 then
                  16575
                else
                  16657+83*(s-308)
              else
                16823+83*(s-310)
      else
        if s<335 then
          if s<324 then
            if s<318 then
              if s<315 then
                17073+84*(s-313)
              else
                if s<316 then
                  17241
                else
                  17325+85*(s-316)
            else
              if s<321 then
                17495+85*(s-318)
              else
                17751+86*(s-321)
          else
            if s<329 then
              18009+87*(s-324)
            else
              if s<332 then
                18445+88*(s-329)
              else
                18709+89*(s-332)
        else
          if s<346 then
            if s<340 then
              if s<337 then
                18976+89*(s-335)
              else
                19155+90*(s-337)
            else
              if s<343 then
                19425+91*(s-340)
              else
                if s<344 then
                  19698
                else
                  19789+92*(s-344)
          else
            if s<352 then
              if s<349 then
                19973+92*(s-346)
              else
                20250+93*(s-349)
            else
              if s<355 then
                20529+94*(s-352)
              else
                if s<356 then
                  20811
                else
                  20905+95*(s-356)

private theorem slice_0 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 40=true := by decide +kernel

private theorem slice_41 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 41=true := by decide +kernel

private theorem slice_42 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 42=true := by decide +kernel

private theorem slice_43 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 43=true := by decide +kernel

private theorem slice_44 :
    FiniteBooleanRows.slice 358 8 (row 45 values) 44=true := by decide +kernel

private theorem rows : (List.range (order 45+1)).all (row 45 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<45 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 ∨ i=42 ∨ i=43 ∨ i=44 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41
  · exact slice_42
  · exact slice_43
  · exact slice_44

theorem profile : Nonempty (Profile 45) :=
  profile_from_rows 45 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData45
