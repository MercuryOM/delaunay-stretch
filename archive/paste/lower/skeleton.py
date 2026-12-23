"""Template. Order follows each boundary away from the vertical symmetry axis."""
# Constants use exact decimal inputs in the checker.
ratio='1.18'
slope=['-.054','-.971','-.938']
extra=[('1.125559','.475346'),('1.962016','-.124644'),('2.59174','.751475'),('3.333759','-1.292054'),('.751379','.321784'),('6','.12')]
def chain(name,i,j):return [name+':'+str(k) for k in range(i,j+(1 if j>=i else -1),1 if j>=i else -1)]
def arrow(name):return name+':0'
def Dots(j,*i):return ['D'+str(j)+str(t) for t in i]
def cells(m):
    # '*' means a supporting line on an exposed arc
    inc=lambda q:chain(q,m,0)
    out=lambda q:chain(q,0,m)
    return dict(
        c=['*','T:0']+out('C'),
        b0=inc('Z')+['*']+out('B'),
        t0=inc('C')+chain('T',3,m),
        a0=inc('B')+['*']+chain('T',0,6)+Dots(0,5,3,1)+out('W0'),
        b1=chain('T',m,21)+out('U'),
        a1=inc('U')+chain('T',18,8)+Dots(0,5,2)+Dots(1,5,3,1)+out('W1'),
        t1=inc('W0')+Dots(0,4)+out('P0'),
        b2=chain('P0',m,1)+out('R0'),
        a2=inc('R0')+Dots(0,0,2)+Dots(1,5,2)+Dots(2,5,3,1)+out('W2'))
def triples():
    for a,b,o in [(0,3,'C:0'),(18,21,'U:0'),(6,8,'D05')]:
        for i in range(a,b):yield ('T:'+str(i),'T:'+str(i+1),o)
    yield ('P0:1','P0:0','R0:0')
    yield ('D00','R0:0','P0:0')
    yield ('D00','P0:0','D04')
    yield ('D04','W0:0','D01')
    for s in [(0,1,4),(0,1,2),(1,2,3),(2,3,5)]:yield tuple(Dots(0,*s))
