# Run from the project root: Rscript --vanilla computation/figure.R
pdf("manuscript/figures/attainable-regions.pdf", width=7, height=3.05,
    useDingbats=FALSE, family="Helvetica")
par(mfrow=c(1,2), mar=c(3.3,3.3,1.5,.5), mgp=c(1.95,.55,0), tcl=-.24)
plot(c(0,1), c(0,1), type="n", xlab="Mean depth / tree height",
     ylab="Entropy / log(n)", main="PDA", las=1, bty="l")
rect(0,0,1,1,border="#196e75",col="#d6eae7",lwd=1.4)
s <- function(x) x-1-x*log(x/2)
a <- uniroot(s,c(.01,1))$root; b <- uniroot(s,c(2,6))$root
x <- seq(a,b,length.out=500)
plot(c(0,4.5),c(0,1),type="n",main="Yule",xlab="Mean depth / log(n)",
     ylab="Entropy / log(n)",las=1,bty="l")
polygon(c(x,b,a),c(pmax(0,s(x)),0,0),col="#f0e4d5",border="#8a541d",lwd=1.4)
points(c(1,2),c(log(2),1),pch=c(23,21),bg="white")
text(1,log(2)-.09,"Full balance",pos=4,cex=.72)
text(2,.91,"Equal weights",pos=4,cex=.72)
invisible(dev.off())
